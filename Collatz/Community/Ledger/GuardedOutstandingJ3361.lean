set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3361.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3361, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3361 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3361.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3361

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










/-- Cell 0 at j = 3361: u = 0 + 3361*2 = 6722, B = 3871954, arrivals 187/122. -/
theorem cell0_arrivals :
    iter 187 3871954 = 1 ∧ iter 122 34847585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3871954 ↔ P 34847585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3871954 ≠ iter k 34847585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3361: u = 1 + 3361*4 = 13445, B = 7744402, arrivals 123/180. -/
theorem cell1_arrivals :
    iter 123 7744402 = 1 ∧ iter 180 69699617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7744402 ↔ P 69699617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7744402 ≠ iter k 69699617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3361: u = 7 + 3361*8 = 26895, B = 15491602, arrivals 89/124. -/
theorem cell2_arrivals :
    iter 89 15491602 = 1 ∧ iter 124 139424417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15491602 ↔ P 139424417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15491602 ≠ iter k 139424417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3361: u = 11 + 3361*16 = 53787, B = 30981394, arrivals 125/125. -/
theorem cell3_arrivals :
    iter 125 30981394 = 1 ∧ iter 125 278832545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30981394 ↔ P 278832545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 8300. -/
theorem cell3_meet : iter 61 30981394 = iter 61 278832545 := by
  decide +kernel
/-- Cell 4 at j = 3361: u = 19 + 3361*32 = 107571, B = 61960978, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 61960978 = 1 ∧ iter 126 557648801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61960978 ↔ P 557648801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 1472024. -/
theorem cell4_meet : iter 26 61960978 = iter 26 557648801 := by
  decide +kernel
/-- Cell 5 at j = 3361: u = 3 + 3361*64 = 215107, B = 123901714, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 123901714 = 1 ∧ iter 89 1115115425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123901714 ↔ P 1115115425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 58, value 29504. -/
theorem cell5_meet : iter 58 123901714 = iter 58 1115115425 := by
  decide +kernel
/-- Cell 6 at j = 3361: u = 99 + 3361*128 = 430307, B = 247856914, arrivals 82/82. -/
theorem cell6_arrivals :
    iter 82 247856914 = 1 ∧ iter 82 2230712225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247856914 ↔ P 2230712225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 1863128. -/
theorem cell6_meet : iter 34 247856914 = iter 34 2230712225 := by
  decide +kernel
/-- Cell 7 at j = 3361: u = 35 + 3361*256 = 860451, B = 495619858, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 495619858 = 1 ∧ iter 91 4460578721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 495619858 ↔ P 4460578721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 74426924. -/
theorem cell7_meet : iter 17 495619858 = iter 17 4460578721 := by
  decide +kernel
/-- Cell 8 at j = 3361: u = 419 + 3361*512 = 1721251, B = 991440658, arrivals 95/95. -/
theorem cell8_arrivals :
    iter 95 991440658 = 1 ∧ iter 95 8922965921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 991440658 ↔ P 8922965921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 125620895. -/
theorem cell8_meet : iter 22 991440658 = iter 22 8922965921 := by
  decide +kernel
/-- Cell 9 at j = 3361: u = 675 + 3361*1024 = 3442339, B = 1982787346, arrivals 215/215. -/
theorem cell9_arrivals :
    iter 215 1982787346 = 1 ∧ iter 215 17845086113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1982787346 ↔ P 17845086113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 38, value 25151357. -/
theorem cell9_meet : iter 38 1982787346 = iter 38 17845086113 := by
  decide +kernel
/-- Cell 10 at j = 3361: u = 163 + 3361*2048 = 6883491, B = 3964890898, arrivals 94/273. -/
theorem cell10_arrivals :
    iter 94 3964890898 = 1 ∧ iter 273 35684018081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3964890898 ↔ P 35684018081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3964890898 ≠ iter k 35684018081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3361: u = 1187 + 3361*4096 = 13767843, B = 7930277650, arrivals 190/190. -/
theorem cell11_arrivals :
    iter 190 7930277650 = 1 ∧ iter 190 71372498849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7930277650 ↔ P 71372498849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 301783097. -/
theorem cell11_meet : iter 38 7930277650 = iter 38 71372498849 := by
  decide +kernel
/-- Cell 12 at j = 3361: u = 7331 + 3361*8192 = 27540643, B = 15863410450, arrivals 134/218. -/
theorem cell12_arrivals :
    iter 134 15863410450 = 1 ∧ iter 218 142770694049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15863410450 ↔ P 142770694049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 15863410450 = iter 217 142770694049 := by
  decide +kernel
/-- Cell 13 at j = 3361: u = 3235 + 3361*16384 = 55069859, B = 31720238866, arrivals 214/200. -/
theorem cell13_arrivals :
    iter 214 31720238866 = 1 ∧ iter 200 285482149793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31720238866 ↔ P 285482149793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 31720238866 = iter 213 285482149793 := by
  decide +kernel
/-- Cell 14 at j = 3361: u = 11427 + 3361*32768 = 110144675, B = 63443332882, arrivals 174/220. -/
theorem cell14_arrivals :
    iter 174 63443332882 = 1 ∧ iter 220 570989995937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63443332882 ↔ P 570989995937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 63443332882 = iter 219 570989995937 := by
  decide +kernel
/-- Cell 16 at j = 3361: u = 27811 + 3361*131072 = 440560803, B = 253763022610, arrivals 100/138. -/
theorem cell16_arrivals :
    iter 100 253763022610 = 1 ∧ iter 138 2283867203489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253763022610 ↔ P 2283867203489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 137, value 2. -/
theorem cell16_meet : iter 137 253763022610 = iter 137 2283867203489 := by
  decide +kernel
/-- Cell 17 at j = 3361: u = 224419 + 3361*262144 = 881290403, B = 507623272210, arrivals 177/223. -/
theorem cell17_arrivals :
    iter 177 507623272210 = 1 ∧ iter 223 4568609449889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507623272210 ↔ P 4568609449889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 222, value 2. -/
theorem cell17_meet : iter 222 507623272210 = iter 222 4568609449889 := by
  decide +kernel
/-- Cell 18 at j = 3361: u = 93347 + 3361*524288 = 1762225315, B = 1015041781522, arrivals 140/140. -/
theorem cell18_arrivals :
    iter 140 1015041781522 = 1 ∧ iter 140 9135376033697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1015041781522 ↔ P 9135376033697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 122, value 101. -/
theorem cell18_meet : iter 122 1015041781522 = iter 122 9135376033697 := by
  decide +kernel
/-- Cell 28 at j = 3361: u = 409824419 + 3361*452984832 = 1522891844771, B = 877185702588178, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 877185702588178 = 1 ∧ iter 202 7894671323293601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 877185702588178 ↔ P 7894671323293601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 73, value 41820409937. -/
theorem cell28_meet : iter 73 877185702588178 = iter 73 7894671323293601 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3361: [0, 1, 2, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3871954 ≠ iter k 34847585 ∧
    iter k 7744402 ≠ iter k 69699617 ∧
    iter k 15491602 ≠ iter k 139424417 ∧
    iter k 3964890898 ≠ iter k 35684018081 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3361
