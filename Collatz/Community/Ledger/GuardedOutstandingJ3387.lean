set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3387.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3387, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3387 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3387.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3387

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










/-- Cell 0 at j = 3387: u = 0 + 3387*2 = 6774, B = 3901906, arrivals 122/68. -/
theorem cell0_arrivals :
    iter 122 3901906 = 1 ∧ iter 68 35117153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3901906 ↔ P 35117153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3901906 = iter 121 35117153 := by
  decide +kernel
/-- Cell 1 at j = 3387: u = 1 + 3387*4 = 13549, B = 7804306, arrivals 123/134. -/
theorem cell1_arrivals :
    iter 123 7804306 = 1 ∧ iter 134 70238753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7804306 ↔ P 70238753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7804306 ≠ iter k 70238753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3387: u = 7 + 3387*8 = 27103, B = 15611410, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 15611410 = 1 ∧ iter 86 140502689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15611410 ↔ P 140502689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 48, value 5222. -/
theorem cell2_meet : iter 48 15611410 = iter 48 140502689 := by
  decide +kernel
/-- Cell 3 at j = 3387: u = 11 + 3387*16 = 54203, B = 31221010, arrivals 163/106. -/
theorem cell3_arrivals :
    iter 163 31221010 = 1 ∧ iter 106 280989089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31221010 ↔ P 280989089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31221010 ≠ iter k 280989089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3387: u = 19 + 3387*32 = 108403, B = 62440210, arrivals 126/107. -/
theorem cell4_arrivals :
    iter 126 62440210 = 1 ∧ iter 107 561961889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62440210 ↔ P 561961889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62440210 ≠ iter k 561961889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3387: u = 3 + 3387*64 = 216771, B = 124860178, arrivals 108/192. -/
theorem cell5_arrivals :
    iter 108 124860178 = 1 ∧ iter 192 1123741601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124860178 ↔ P 1123741601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 124860178 = iter 191 1123741601 := by
  decide +kernel
/-- Cell 6 at j = 3387: u = 99 + 3387*128 = 433635, B = 249773842, arrivals 231/166. -/
theorem cell6_arrivals :
    iter 231 249773842 = 1 ∧ iter 166 2247964577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249773842 ↔ P 2247964577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 249773842 ≠ iter k 2247964577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3387: u = 35 + 3387*256 = 867107, B = 499453714, arrivals 129/140. -/
theorem cell7_arrivals :
    iter 129 499453714 = 1 ∧ iter 140 4495083425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499453714 ↔ P 4495083425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 499453714 ≠ iter k 4495083425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3387: u = 419 + 3387*512 = 1734563, B = 999108370, arrivals 76/149. -/
theorem cell8_arrivals :
    iter 76 999108370 = 1 ∧ iter 149 8991975329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999108370 ↔ P 8991975329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 999108370 ≠ iter k 8991975329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3387: u = 675 + 3387*1024 = 3468963, B = 1998122770, arrivals 169/77. -/
theorem cell9_arrivals :
    iter 169 1998122770 = 1 ∧ iter 77 17983104929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1998122770 ↔ P 17983104929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1998122770 = iter 168 17983104929 := by
  decide +kernel
/-- Cell 10 at j = 3387: u = 163 + 3387*2048 = 6936739, B = 3995561746, arrivals 94/159. -/
theorem cell10_arrivals :
    iter 94 3995561746 = 1 ∧ iter 159 35960055713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3995561746 ↔ P 35960055713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3995561746 ≠ iter k 35960055713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3387: u = 1187 + 3387*4096 = 13874339, B = 7991619346, arrivals 114/128. -/
theorem cell11_arrivals :
    iter 114 7991619346 = 1 ∧ iter 128 71924574113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7991619346 ↔ P 71924574113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 7991619346 = iter 127 71924574113 := by
  decide +kernel
/-- Cell 12 at j = 3387: u = 7331 + 3387*8192 = 27753635, B = 15986093842, arrivals 237/237. -/
theorem cell12_arrivals :
    iter 237 15986093842 = 1 ∧ iter 237 143874844577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15986093842 ↔ P 143874844577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 125. -/
theorem cell12_meet : iter 168 15986093842 = iter 168 143874844577 := by
  decide +kernel
/-- Cell 13 at j = 3387: u = 3235 + 3387*16384 = 55495843, B = 31965605650, arrivals 322/146. -/
theorem cell13_arrivals :
    iter 322 31965605650 = 1 ∧ iter 146 287690450849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31965605650 ↔ P 287690450849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 321, value 2. -/
theorem cell13_meet : iter 321 31965605650 = iter 321 287690450849 := by
  decide +kernel
/-- Cell 14 at j = 3387: u = 11427 + 3387*32768 = 110996643, B = 63934066450, arrivals 131/131. -/
theorem cell14_arrivals :
    iter 131 63934066450 = 1 ∧ iter 131 575406598049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63934066450 ↔ P 575406598049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 109, value 1910. -/
theorem cell14_meet : iter 109 63934066450 = iter 109 575406598049 := by
  decide +kernel
/-- Cell 16 at j = 3387: u = 27811 + 3387*131072 = 443968675, B = 255725956882, arrivals 149/149. -/
theorem cell16_arrivals :
    iter 149 255725956882 = 1 ∧ iter 149 2301533611937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255725956882 ↔ P 2301533611937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 506279090. -/
theorem cell16_meet : iter 28 255725956882 = iter 28 2301533611937 := by
  decide +kernel
/-- Cell 17 at j = 3387: u = 224419 + 3387*262144 = 888106147, B = 511549140754, arrivals 150/134. -/
theorem cell17_arrivals :
    iter 150 511549140754 = 1 ∧ iter 134 4603942266785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511549140754 ↔ P 4603942266785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 149, value 2. -/
theorem cell17_meet : iter 149 511549140754 = iter 149 4603942266785 := by
  decide +kernel
/-- Cell 18 at j = 3387: u = 93347 + 3387*524288 = 1775856803, B = 1022893518610, arrivals 132/121. -/
theorem cell18_arrivals :
    iter 132 1022893518610 = 1 ∧ iter 121 9206041667489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022893518610 ↔ P 9206041667489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1022893518610 ≠ iter k 9206041667489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3387: u = 409824419 + 3387*452984832 = 1534669450403, B = 883969603432210, arrivals 294/313. -/
theorem cell28_arrivals :
    iter 294 883969603432210 = 1 ∧ iter 313 7955726430889889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883969603432210 ↔ P 7955726430889889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 883969603432210 ≠ iter k 7955726430889889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3387: [1, 3, 4, 6, 7, 8, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7804306 ≠ iter k 70238753 ∧
    iter k 31221010 ≠ iter k 280989089 ∧
    iter k 62440210 ≠ iter k 561961889 ∧
    iter k 249773842 ≠ iter k 2247964577 ∧
    iter k 499453714 ≠ iter k 4495083425 ∧
    iter k 999108370 ≠ iter k 8991975329 ∧
    iter k 3995561746 ≠ iter k 35960055713 ∧
    iter k 1022893518610 ≠ iter k 9206041667489 ∧
    iter k 883969603432210 ≠ iter k 7955726430889889 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3387
