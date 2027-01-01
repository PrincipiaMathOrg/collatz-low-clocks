set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4137.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4137, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4137 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4137.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4137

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










/-- Cell 0 at j = 4137: u = 0 + 4137*2 = 8274, B = 4765906, arrivals 97/230. -/
theorem cell0_arrivals :
    iter 97 4765906 = 1 ∧ iter 230 42893153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4765906 ↔ P 42893153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4765906 ≠ iter k 42893153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4137: u = 1 + 4137*4 = 16549, B = 9532306, arrivals 71/90. -/
theorem cell1_arrivals :
    iter 71 9532306 = 1 ∧ iter 90 85790753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9532306 ↔ P 85790753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9532306 ≠ iter k 85790753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4137: u = 7 + 4137*8 = 33103, B = 19067410, arrivals 175/129. -/
theorem cell2_arrivals :
    iter 175 19067410 = 1 ∧ iter 129 171606689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19067410 ↔ P 171606689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 19067410 = iter 174 171606689 := by
  decide +kernel
/-- Cell 3 at j = 4137: u = 11 + 4137*16 = 66203, B = 38133010, arrivals 176/119. -/
theorem cell3_arrivals :
    iter 176 38133010 = 1 ∧ iter 119 343197089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38133010 ↔ P 343197089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38133010 ≠ iter k 343197089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4137: u = 19 + 4137*32 = 132403, B = 76264210, arrivals 177/123. -/
theorem cell4_arrivals :
    iter 177 76264210 = 1 ∧ iter 123 686377889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76264210 ↔ P 686377889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 76264210 = iter 176 686377889 := by
  decide +kernel
/-- Cell 5 at j = 4137: u = 3 + 4137*64 = 264771, B = 152508178, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 152508178 = 1 ∧ iter 159 1372573601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152508178 ↔ P 1372573601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 18342335. -/
theorem cell5_meet : iter 30 152508178 = iter 30 1372573601 := by
  decide +kernel
/-- Cell 6 at j = 4137: u = 99 + 4137*128 = 529635, B = 305069842, arrivals 122/160. -/
theorem cell6_arrivals :
    iter 122 305069842 = 1 ∧ iter 160 2745628577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305069842 ↔ P 2745628577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 159, value 2. -/
theorem cell6_meet : iter 159 305069842 = iter 159 2745628577 := by
  decide +kernel
/-- Cell 7 at j = 4137: u = 35 + 4137*256 = 1059107, B = 610045714, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 610045714 = 1 ∧ iter 172 5490411425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610045714 ↔ P 5490411425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 91610183. -/
theorem cell7_meet : iter 17 610045714 = iter 17 5490411425 := by
  decide +kernel
/-- Cell 8 at j = 4137: u = 419 + 4137*512 = 2118563, B = 1220292370, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1220292370 = 1 ∧ iter 108 10982631329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1220292370 ↔ P 10982631329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 68718953. -/
theorem cell8_meet : iter 20 1220292370 = iter 20 10982631329 := by
  decide +kernel
/-- Cell 9 at j = 4137: u = 675 + 4137*1024 = 4236963, B = 2440490770, arrivals 109/109. -/
theorem cell9_arrivals :
    iter 109 2440490770 = 1 ∧ iter 109 21964416929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2440490770 ↔ P 21964416929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 68716307. -/
theorem cell9_meet : iter 21 2440490770 = iter 21 21964416929 := by
  decide +kernel
/-- Cell 10 at j = 4137: u = 163 + 4137*2048 = 8472739, B = 4880297746, arrivals 183/229. -/
theorem cell10_arrivals :
    iter 183 4880297746 = 1 ∧ iter 229 43922679713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4880297746 ↔ P 43922679713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 228, value 2. -/
theorem cell10_meet : iter 228 4880297746 = iter 228 43922679713 := by
  decide +kernel
/-- Cell 11 at j = 4137: u = 1187 + 4137*4096 = 16946339, B = 9761091346, arrivals 100/100. -/
theorem cell11_arrivals :
    iter 100 9761091346 = 1 ∧ iter 100 87849822113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9761091346 ↔ P 87849822113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 260883929. -/
theorem cell11_meet : iter 29 9761091346 = iter 29 87849822113 := by
  decide +kernel
/-- Cell 12 at j = 4137: u = 7331 + 4137*8192 = 33897635, B = 19525037842, arrivals 139/185. -/
theorem cell12_arrivals :
    iter 139 19525037842 = 1 ∧ iter 185 175725340577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19525037842 ↔ P 175725340577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 184, value 2. -/
theorem cell12_meet : iter 184 19525037842 = iter 184 175725340577 := by
  decide +kernel
/-- Cell 13 at j = 4137: u = 3235 + 4137*16384 = 67783843, B = 39043493650, arrivals 224/186. -/
theorem cell13_arrivals :
    iter 224 39043493650 = 1 ∧ iter 186 351391442849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39043493650 ↔ P 351391442849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 223, value 2. -/
theorem cell13_meet : iter 223 39043493650 = iter 223 351391442849 := by
  decide +kernel
/-- Cell 14 at j = 4137: u = 11427 + 4137*32768 = 135572643, B = 78089842450, arrivals 187/187. -/
theorem cell14_arrivals :
    iter 187 78089842450 = 1 ∧ iter 187 702808582049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78089842450 ↔ P 702808582049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 293498597. -/
theorem cell14_meet : iter 35 78089842450 = iter 35 702808582049 := by
  decide +kernel
/-- Cell 16 at j = 4137: u = 27811 + 4137*131072 = 542272675, B = 312349060882, arrivals 105/151. -/
theorem cell16_arrivals :
    iter 105 312349060882 = 1 ∧ iter 151 2811141547937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 312349060882 ↔ P 2811141547937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 312349060882 = iter 150 2811141547937 := by
  decide +kernel
/-- Cell 17 at j = 4137: u = 224419 + 4137*262144 = 1084714147, B = 624795348754, arrivals 190/198. -/
theorem cell17_arrivals :
    iter 190 624795348754 = 1 ∧ iter 198 5623158138785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624795348754 ↔ P 5623158138785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 197, value 2. -/
theorem cell17_meet : iter 197 624795348754 = iter 197 5623158138785 := by
  decide +kernel
/-- Cell 18 at j = 4137: u = 93347 + 4137*524288 = 2169072803, B = 1249385934610, arrivals 199/175. -/
theorem cell18_arrivals :
    iter 199 1249385934610 = 1 ∧ iter 175 11244473411489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1249385934610 ↔ P 11244473411489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 1249385934610 = iter 198 11244473411489 := by
  decide +kernel
/-- Cell 28 at j = 4137: u = 409824419 + 4137*452984832 = 1874408074403, B = 1079659050856210, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 1079659050856210 = 1 ∧ iter 242 9716931457705889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079659050856210 ↔ P 9716931457705889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 338155819463. -/
theorem cell28_meet : iter 37 1079659050856210 = iter 37 9716931457705889 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 4137: [0, 1, 3]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4765906 ≠ iter k 42893153 ∧
    iter k 9532306 ≠ iter k 85790753 ∧
    iter k 38133010 ≠ iter k 343197089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k⟩

end GuardedOutstandingJ4137
