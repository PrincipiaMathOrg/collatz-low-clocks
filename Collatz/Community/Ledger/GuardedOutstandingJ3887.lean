set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3887.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3887, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3887 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3887.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3887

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










/-- Cell 0 at j = 3887: u = 0 + 3887*2 = 7774, B = 4477906, arrivals 81/138. -/
theorem cell0_arrivals :
    iter 81 4477906 = 1 ∧ iter 138 40301153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4477906 ↔ P 40301153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4477906 ≠ iter k 40301153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3887: u = 1 + 3887*4 = 15549, B = 8956306, arrivals 47/109. -/
theorem cell1_arrivals :
    iter 47 8956306 = 1 ∧ iter 109 80606753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8956306 ↔ P 80606753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 8956306 = iter 108 80606753 := by
  decide +kernel
/-- Cell 2 at j = 3887: u = 7 + 3887*8 = 31103, B = 17915410, arrivals 167/110. -/
theorem cell2_arrivals :
    iter 167 17915410 = 1 ∧ iter 110 161238689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17915410 ↔ P 161238689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17915410 ≠ iter k 161238689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3887: u = 11 + 3887*16 = 62203, B = 35829010, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 35829010 = 1 ∧ iter 114 322461089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35829010 ↔ P 322461089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 957602. -/
theorem cell3_meet : iter 29 35829010 = iter 29 322461089 := by
  decide +kernel
/-- Cell 4 at j = 3887: u = 19 + 3887*32 = 124403, B = 71656210, arrivals 115/169. -/
theorem cell4_arrivals :
    iter 115 71656210 = 1 ∧ iter 169 644905889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71656210 ↔ P 644905889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 71656210 = iter 168 644905889 := by
  decide +kernel
/-- Cell 5 at j = 3887: u = 3 + 3887*64 = 248771, B = 143292178, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 143292178 = 1 ∧ iter 181 1289629601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143292178 ↔ P 1289629601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 34, value 29082233. -/
theorem cell5_meet : iter 34 143292178 = iter 34 1289629601 := by
  decide +kernel
/-- Cell 6 at j = 3887: u = 99 + 3887*128 = 497635, B = 286637842, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 286637842 = 1 ∧ iter 87 2579740577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286637842 ↔ P 2579740577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 538661. -/
theorem cell6_meet : iter 36 286637842 = iter 36 2579740577 := by
  decide +kernel
/-- Cell 7 at j = 3887: u = 35 + 3887*256 = 995107, B = 573181714, arrivals 115/115. -/
theorem cell7_arrivals :
    iter 115 573181714 = 1 ∧ iter 115 5158635425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573181714 ↔ P 5158635425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 129111509. -/
theorem cell7_meet : iter 18 573181714 = iter 18 5158635425 := by
  decide +kernel
/-- Cell 8 at j = 3887: u = 419 + 3887*512 = 1990563, B = 1146564370, arrivals 89/173. -/
theorem cell8_arrivals :
    iter 89 1146564370 = 1 ∧ iter 173 10319079329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146564370 ↔ P 10319079329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 1146564370 = iter 172 10319079329 := by
  decide +kernel
/-- Cell 9 at j = 3887: u = 675 + 3887*1024 = 3980963, B = 2293034770, arrivals 193/155. -/
theorem cell9_arrivals :
    iter 193 2293034770 = 1 ∧ iter 155 20637312929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2293034770 ↔ P 20637312929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 192, value 2. -/
theorem cell9_meet : iter 192 2293034770 = iter 192 20637312929 := by
  decide +kernel
/-- Cell 10 at j = 3887: u = 163 + 3887*2048 = 7960739, B = 4585385746, arrivals 91/240. -/
theorem cell10_arrivals :
    iter 91 4585385746 = 1 ∧ iter 240 41268471713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4585385746 ↔ P 41268471713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4585385746 ≠ iter k 41268471713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3887: u = 1187 + 3887*4096 = 15922339, B = 9171267346, arrivals 119/149. -/
theorem cell11_arrivals :
    iter 119 9171267346 = 1 ∧ iter 149 82541406113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9171267346 ↔ P 82541406113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 9171267346 = iter 148 82541406113 := by
  decide +kernel
/-- Cell 12 at j = 3887: u = 7331 + 3887*8192 = 31849635, B = 18345389842, arrivals 169/150. -/
theorem cell12_arrivals :
    iter 169 18345389842 = 1 ∧ iter 150 165108508577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18345389842 ↔ P 165108508577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18345389842 ≠ iter k 165108508577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3887: u = 3235 + 3887*16384 = 63687843, B = 36684197650, arrivals 121/173. -/
theorem cell13_arrivals :
    iter 121 36684197650 = 1 ∧ iter 173 330157778849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36684197650 ↔ P 330157778849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 36684197650 = iter 172 330157778849 := by
  decide +kernel
/-- Cell 14 at j = 3887: u = 11427 + 3887*32768 = 127380643, B = 73371250450, arrivals 122/125. -/
theorem cell14_arrivals :
    iter 122 73371250450 = 1 ∧ iter 125 660341254049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73371250450 ↔ P 660341254049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73371250450 ≠ iter k 660341254049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3887: u = 27811 + 3887*131072 = 509504675, B = 293474692882, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 293474692882 = 1 ∧ iter 176 2641272235937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293474692882 ↔ P 2641272235937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 117, value 24959. -/
theorem cell16_meet : iter 117 293474692882 = iter 117 2641272235937 := by
  decide +kernel
/-- Cell 17 at j = 3887: u = 224419 + 3887*262144 = 1019178147, B = 587046612754, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 587046612754 = 1 ∧ iter 177 5283419514785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587046612754 ↔ P 5283419514785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 103, value 374015. -/
theorem cell17_meet : iter 103 587046612754 = iter 103 5283419514785 := by
  decide +kernel
/-- Cell 18 at j = 3887: u = 93347 + 3887*524288 = 2038000803, B = 1173888462610, arrivals 118/202. -/
theorem cell18_arrivals :
    iter 118 1173888462610 = 1 ∧ iter 202 10564996163489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173888462610 ↔ P 10564996163489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1173888462610 = iter 201 10564996163489 := by
  decide +kernel
/-- Cell 28 at j = 3887: u = 409824419 + 3887*452984832 = 1761161866403, B = 1014429235048210, arrivals 264/183. -/
theorem cell28_arrivals :
    iter 264 1014429235048210 = 1 ∧ iter 183 9129863115433889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014429235048210 ↔ P 9129863115433889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1014429235048210 ≠ iter k 9129863115433889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3887: [0, 2, 10, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4477906 ≠ iter k 40301153 ∧
    iter k 17915410 ≠ iter k 161238689 ∧
    iter k 4585385746 ≠ iter k 41268471713 ∧
    iter k 18345389842 ≠ iter k 165108508577 ∧
    iter k 73371250450 ≠ iter k 660341254049 ∧
    iter k 1014429235048210 ≠ iter k 9129863115433889 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3887
