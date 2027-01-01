set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2840.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2840, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2840 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2840.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2840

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










/-- Cell 0 at j = 2840: u = 0 + 2840*2 = 5680, B = 3271762, arrivals 82/136. -/
theorem cell0_arrivals :
    iter 82 3271762 = 1 ∧ iter 136 29445857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3271762 ↔ P 29445857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 135, value 2. -/
theorem cell0_meet : iter 135 3271762 = iter 135 29445857 := by
  decide +kernel
/-- Cell 1 at j = 2840: u = 1 + 2840*4 = 11361, B = 6544018, arrivals 99/129. -/
theorem cell1_arrivals :
    iter 99 6544018 = 1 ∧ iter 129 58896161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6544018 ↔ P 58896161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6544018 = iter 128 58896161 := by
  decide +kernel
/-- Cell 2 at j = 2840: u = 7 + 2840*8 = 22727, B = 13090834, arrivals 138/119. -/
theorem cell2_arrivals :
    iter 138 13090834 = 1 ∧ iter 119 117817505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13090834 ↔ P 117817505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13090834 ≠ iter k 117817505 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2840: u = 11 + 2840*16 = 45451, B = 26179858, arrivals 112/131. -/
theorem cell3_arrivals :
    iter 112 26179858 = 1 ∧ iter 131 235618721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26179858 ↔ P 235618721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26179858 ≠ iter k 235618721 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2840: u = 19 + 2840*32 = 90899, B = 52357906, arrivals 205/113. -/
theorem cell4_arrivals :
    iter 205 52357906 = 1 ∧ iter 113 471221153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52357906 ↔ P 471221153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 204, value 2. -/
theorem cell4_meet : iter 204 52357906 = iter 204 471221153 := by
  decide +kernel
/-- Cell 5 at j = 2840: u = 3 + 2840*64 = 181763, B = 104695570, arrivals 103/103. -/
theorem cell5_arrivals :
    iter 103 104695570 = 1 ∧ iter 103 942260129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104695570 ↔ P 942260129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 100734860. -/
theorem cell5_meet : iter 27 104695570 = iter 27 942260129 := by
  decide +kernel
/-- Cell 6 at j = 2840: u = 99 + 2840*128 = 363619, B = 209444626, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 209444626 = 1 ∧ iter 161 1885001633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209444626 ↔ P 1885001633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 354638. -/
theorem cell6_meet : iter 52 209444626 = iter 52 1885001633 := by
  decide +kernel
/-- Cell 7 at j = 2840: u = 35 + 2840*256 = 727075, B = 418795282, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 418795282 = 1 ∧ iter 105 3769157537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418795282 ↔ P 3769157537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 41926817. -/
theorem cell7_meet : iter 16 418795282 = iter 16 3769157537 := by
  decide +kernel
/-- Cell 8 at j = 2840: u = 419 + 2840*512 = 1454499, B = 837791506, arrivals 106/106. -/
theorem cell8_arrivals :
    iter 106 837791506 = 1 ∧ iter 106 7540123553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 837791506 ↔ P 7540123553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 62905313. -/
theorem cell8_meet : iter 18 837791506 = iter 18 7540123553 := by
  decide +kernel
/-- Cell 9 at j = 2840: u = 675 + 2840*1024 = 2908835, B = 1675489042, arrivals 137/137. -/
theorem cell9_arrivals :
    iter 137 1675489042 = 1 ∧ iter 137 15079401377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1675489042 ↔ P 15079401377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 26536691. -/
theorem cell9_meet : iter 25 1675489042 = iter 25 15079401377 := by
  decide +kernel
/-- Cell 10 at j = 2840: u = 163 + 2840*2048 = 5816483, B = 3350294290, arrivals 81/184. -/
theorem cell10_arrivals :
    iter 81 3350294290 = 1 ∧ iter 184 30152648609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3350294290 ↔ P 30152648609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3350294290 ≠ iter k 30152648609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2840: u = 1187 + 2840*4096 = 11633827, B = 6701084434, arrivals 109/269. -/
theorem cell11_arrivals :
    iter 109 6701084434 = 1 ∧ iter 269 60309759905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6701084434 ↔ P 60309759905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 268, value 2. -/
theorem cell11_meet : iter 268 6701084434 = iter 268 60309759905 := by
  decide +kernel
/-- Cell 12 at j = 2840: u = 7331 + 2840*8192 = 23272611, B = 13405024018, arrivals 194/186. -/
theorem cell12_arrivals :
    iter 194 13405024018 = 1 ∧ iter 186 120645216161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13405024018 ↔ P 120645216161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13405024018 = iter 193 120645216161 := by
  decide +kernel
/-- Cell 13 at j = 2840: u = 3235 + 2840*16384 = 46533795, B = 26803466002, arrivals 271/233. -/
theorem cell13_arrivals :
    iter 271 26803466002 = 1 ∧ iter 233 241231194017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26803466002 ↔ P 241231194017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 270, value 2. -/
theorem cell13_meet : iter 270 26803466002 = iter 270 241231194017 := by
  decide +kernel
/-- Cell 14 at j = 2840: u = 11427 + 2840*32768 = 93072547, B = 53609787154, arrivals 112/272. -/
theorem cell14_arrivals :
    iter 112 53609787154 = 1 ∧ iter 272 482488084385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53609787154 ↔ P 482488084385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 271, value 2. -/
theorem cell14_meet : iter 271 53609787154 = iter 271 482488084385 := by
  decide +kernel
/-- Cell 16 at j = 2840: u = 27811 + 2840*131072 = 372272291, B = 214428839698, arrivals 114/282. -/
theorem cell16_arrivals :
    iter 114 214428839698 = 1 ∧ iter 282 1929859557281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214428839698 ↔ P 1929859557281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 281, value 2. -/
theorem cell16_meet : iter 281 214428839698 = iter 281 1929859557281 := by
  decide +kernel
/-- Cell 17 at j = 2840: u = 224419 + 2840*262144 = 744713379, B = 428954906386, arrivals 145/294. -/
theorem cell17_arrivals :
    iter 145 428954906386 = 1 ∧ iter 294 3860594157473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428954906386 ↔ P 3860594157473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 428954906386 ≠ iter k 3860594157473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2840: u = 93347 + 2840*524288 = 1489071267, B = 857705049874, arrivals 200/154. -/
theorem cell18_arrivals :
    iter 200 857705049874 = 1 ∧ iter 154 7719345448865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 857705049874 ↔ P 7719345448865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 857705049874 = iter 199 7719345448865 := by
  decide +kernel
/-- Cell 28 at j = 2840: u = 409824419 + 2840*452984832 = 1286886747299, B = 741246766444306, arrivals 167/167. -/
theorem cell28_arrivals :
    iter 167 741246766444306 = 1 ∧ iter 167 6671220897998753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741246766444306 ↔ P 6671220897998753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 20660015000. -/
theorem cell28_meet : iter 50 741246766444306 = iter 50 6671220897998753 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2840: [2, 3, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13090834 ≠ iter k 117817505 ∧
    iter k 26179858 ≠ iter k 235618721 ∧
    iter k 3350294290 ≠ iter k 30152648609 ∧
    iter k 428954906386 ≠ iter k 3860594157473 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2840
