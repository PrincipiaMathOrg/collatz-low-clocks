set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1887.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1887, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1887 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1887.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1887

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










/-- Cell 0 at j = 1887: u = 0 + 1887*2 = 3774, B = 2173906, arrivals 137/72. -/
theorem cell0_arrivals :
    iter 137 2173906 = 1 ∧ iter 72 19565153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2173906 ↔ P 19565153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2173906 ≠ iter k 19565153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1887: u = 1 + 1887*4 = 7549, B = 4348306, arrivals 81/138. -/
theorem cell1_arrivals :
    iter 81 4348306 = 1 ∧ iter 138 39134753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4348306 ↔ P 39134753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4348306 ≠ iter k 39134753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1887: u = 7 + 1887*8 = 15103, B = 8699410, arrivals 101/139. -/
theorem cell2_arrivals :
    iter 101 8699410 = 1 ∧ iter 139 78294689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8699410 ↔ P 78294689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 138, value 2. -/
theorem cell2_meet : iter 138 8699410 = iter 138 78294689 := by
  decide +kernel
/-- Cell 3 at j = 1887: u = 11 + 1887*16 = 30203, B = 17397010, arrivals 83/140. -/
theorem cell3_arrivals :
    iter 83 17397010 = 1 ∧ iter 140 156573089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17397010 ↔ P 156573089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 17397010 ≠ iter k 156573089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1887: u = 19 + 1887*32 = 60403, B = 34792210, arrivals 141/122. -/
theorem cell4_arrivals :
    iter 141 34792210 = 1 ∧ iter 122 313129889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34792210 ↔ P 313129889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 34792210 ≠ iter k 313129889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1887: u = 3 + 1887*64 = 120771, B = 69564178, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 69564178 = 1 ∧ iter 123 626077601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69564178 ↔ P 626077601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 628202. -/
theorem cell5_meet : iter 48 69564178 = iter 48 626077601 := by
  decide +kernel
/-- Cell 6 at j = 1887: u = 99 + 1887*128 = 241635, B = 139181842, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 139181842 = 1 ∧ iter 124 1252636577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139181842 ↔ P 1252636577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 2513774. -/
theorem cell6_meet : iter 47 139181842 = iter 47 1252636577 := by
  decide +kernel
/-- Cell 7 at j = 1887: u = 35 + 1887*256 = 483107, B = 278269714, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 278269714 = 1 ∧ iter 87 2504427425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278269714 ↔ P 2504427425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 62681384. -/
theorem cell7_meet : iter 18 278269714 = iter 18 2504427425 := by
  decide +kernel
/-- Cell 8 at j = 1887: u = 419 + 1887*512 = 966563, B = 556740370, arrivals 164/145. -/
theorem cell8_arrivals :
    iter 164 556740370 = 1 ∧ iter 145 5010663329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 556740370 ↔ P 5010663329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 556740370 ≠ iter k 5010663329 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1887: u = 675 + 1887*1024 = 1932963, B = 1113386770, arrivals 203/146. -/
theorem cell9_arrivals :
    iter 203 1113386770 = 1 ∧ iter 146 10020480929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1113386770 ↔ P 10020480929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1113386770 ≠ iter k 10020480929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1887: u = 163 + 1887*2048 = 3864739, B = 2226089746, arrivals 128/128. -/
theorem cell10_arrivals :
    iter 128 2226089746 = 1 ∧ iter 128 20034807713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2226089746 ↔ P 20034807713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 91, value 2657. -/
theorem cell10_meet : iter 91 2226089746 = iter 91 20034807713 := by
  decide +kernel
/-- Cell 11 at j = 1887: u = 1187 + 1887*4096 = 7730339, B = 4452675346, arrivals 148/178. -/
theorem cell11_arrivals :
    iter 148 4452675346 = 1 ∧ iter 178 40074078113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4452675346 ↔ P 40074078113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 177, value 2. -/
theorem cell11_meet : iter 177 4452675346 = iter 177 40074078113 := by
  decide +kernel
/-- Cell 12 at j = 1887: u = 7331 + 1887*8192 = 15465635, B = 8908205842, arrivals 149/130. -/
theorem cell12_arrivals :
    iter 149 8908205842 = 1 ∧ iter 130 80173852577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8908205842 ↔ P 80173852577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8908205842 ≠ iter k 80173852577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1887: u = 3235 + 1887*16384 = 30919843, B = 17809829650, arrivals 177/215. -/
theorem cell13_arrivals :
    iter 177 17809829650 = 1 ∧ iter 215 160288466849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17809829650 ↔ P 160288466849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 17809829650 = iter 214 160288466849 := by
  decide +kernel
/-- Cell 14 at j = 1887: u = 11427 + 1887*32768 = 61844643, B = 35622514450, arrivals 162/162. -/
theorem cell14_arrivals :
    iter 162 35622514450 = 1 ∧ iter 162 320602630049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35622514450 ↔ P 320602630049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 1154. -/
theorem cell14_meet : iter 139 35622514450 = iter 139 320602630049 := by
  decide +kernel
/-- Cell 16 at j = 1887: u = 27811 + 1887*131072 = 247360675, B = 142479748882, arrivals 134/153. -/
theorem cell16_arrivals :
    iter 134 142479748882 = 1 ∧ iter 153 1282317739937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142479748882 ↔ P 1282317739937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 142479748882 ≠ iter k 1282317739937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1887: u = 224419 + 1887*262144 = 494890147, B = 285056724754, arrivals 238/238. -/
theorem cell17_arrivals :
    iter 238 285056724754 = 1 ∧ iter 238 2565510522785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285056724754 ↔ P 2565510522785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 31529. -/
theorem cell17_meet : iter 161 285056724754 = iter 161 2565510522785 := by
  decide +kernel
/-- Cell 18 at j = 1887: u = 93347 + 1887*524288 = 989424803, B = 569908686610, arrivals 136/174. -/
theorem cell18_arrivals :
    iter 136 569908686610 = 1 ∧ iter 174 5129178179489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569908686610 ↔ P 5129178179489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 569908686610 = iter 173 5129178179489 := by
  decide +kernel
/-- Cell 28 at j = 1887: u = 409824419 + 1887*452984832 = 855192202403, B = 492590708584210, arrivals 155/155. -/
theorem cell28_arrivals :
    iter 155 492590708584210 = 1 ∧ iter 155 4433316377257889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492590708584210 ↔ P 4433316377257889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 104258226179. -/
theorem cell28_meet : iter 55 492590708584210 = iter 55 4433316377257889 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1887: [0, 1, 3, 4, 8, 9, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2173906 ≠ iter k 19565153 ∧
    iter k 4348306 ≠ iter k 39134753 ∧
    iter k 17397010 ≠ iter k 156573089 ∧
    iter k 34792210 ≠ iter k 313129889 ∧
    iter k 556740370 ≠ iter k 5010663329 ∧
    iter k 1113386770 ≠ iter k 10020480929 ∧
    iter k 8908205842 ≠ iter k 80173852577 ∧
    iter k 142479748882 ≠ iter k 1282317739937 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1887
