set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2401.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2401, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2401 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2401.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2401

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










/-- Cell 0 at j = 2401: u = 0 + 2401*2 = 4802, B = 2766034, arrivals 169/123. -/
theorem cell0_arrivals :
    iter 169 2766034 = 1 ∧ iter 123 24894305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2766034 ↔ P 24894305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 168, value 2. -/
theorem cell0_meet : iter 168 2766034 = iter 168 24894305 := by
  decide +kernel
/-- Cell 1 at j = 2401: u = 1 + 2401*4 = 9605, B = 5532562, arrivals 132/124. -/
theorem cell1_arrivals :
    iter 132 5532562 = 1 ∧ iter 124 49793057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5532562 ↔ P 49793057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 5532562 = iter 131 49793057 := by
  decide +kernel
/-- Cell 2 at j = 2401: u = 7 + 2401*8 = 19215, B = 11067922, arrivals 114/141. -/
theorem cell2_arrivals :
    iter 114 11067922 = 1 ∧ iter 141 99611297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11067922 ↔ P 99611297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11067922 ≠ iter k 99611297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2401: u = 11 + 2401*16 = 38427, B = 22134034, arrivals 134/142. -/
theorem cell3_arrivals :
    iter 134 22134034 = 1 ∧ iter 142 199206305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22134034 ↔ P 199206305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 22134034 = iter 141 199206305 := by
  decide +kernel
/-- Cell 4 at j = 2401: u = 19 + 2401*32 = 76851, B = 44266258, arrivals 62/143. -/
theorem cell4_arrivals :
    iter 62 44266258 = 1 ∧ iter 143 398396321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44266258 ↔ P 398396321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44266258 ≠ iter k 398396321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2401: u = 3 + 2401*64 = 153667, B = 88512274, arrivals 128/136. -/
theorem cell5_arrivals :
    iter 128 88512274 = 1 ∧ iter 136 796610465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88512274 ↔ P 796610465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 135, value 2. -/
theorem cell5_meet : iter 135 88512274 = iter 135 796610465 := by
  decide +kernel
/-- Cell 6 at j = 2401: u = 99 + 2401*128 = 307427, B = 177078034, arrivals 129/175. -/
theorem cell6_arrivals :
    iter 129 177078034 = 1 ∧ iter 175 1593702305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177078034 ↔ P 1593702305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 174, value 2. -/
theorem cell6_meet : iter 174 177078034 = iter 174 1593702305 := by
  decide +kernel
/-- Cell 7 at j = 2401: u = 35 + 2401*256 = 614691, B = 354062098, arrivals 176/176. -/
theorem cell7_arrivals :
    iter 176 354062098 = 1 ∧ iter 176 3186558881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354062098 ↔ P 3186558881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 53169284. -/
theorem cell7_meet : iter 17 354062098 = iter 17 3186558881 := by
  decide +kernel
/-- Cell 8 at j = 2401: u = 419 + 2401*512 = 1229731, B = 708325138, arrivals 223/196. -/
theorem cell8_arrivals :
    iter 223 708325138 = 1 ∧ iter 196 6374926241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 708325138 ↔ P 6374926241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 708325138 ≠ iter k 6374926241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2401: u = 675 + 2401*1024 = 2459299, B = 1416556306, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1416556306 = 1 ∧ iter 178 12749006753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1416556306 ↔ P 12749006753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 89742674. -/
theorem cell9_meet : iter 23 1416556306 = iter 23 12749006753 := by
  decide +kernel
/-- Cell 10 at j = 2401: u = 163 + 2401*2048 = 4917411, B = 2832428818, arrivals 179/160. -/
theorem cell10_arrivals :
    iter 179 2832428818 = 1 ∧ iter 160 25491859361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2832428818 ↔ P 25491859361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2832428818 ≠ iter k 25491859361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2401: u = 1187 + 2401*4096 = 9835683, B = 5665353490, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5665353490 = 1 ∧ iter 134 50988181409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5665353490 ↔ P 50988181409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 41, value 8983019. -/
theorem cell11_meet : iter 41 5665353490 = iter 41 50988181409 := by
  decide +kernel
/-- Cell 12 at j = 2401: u = 7331 + 2401*8192 = 19676323, B = 11333562130, arrivals 189/151. -/
theorem cell12_arrivals :
    iter 189 11333562130 = 1 ∧ iter 151 102002059169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11333562130 ↔ P 102002059169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11333562130 = iter 188 102002059169 := by
  decide +kernel
/-- Cell 13 at j = 2401: u = 3235 + 2401*16384 = 39341219, B = 22660542226, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 22660542226 = 1 ∧ iter 182 203944880033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22660542226 ↔ P 203944880033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 8093540. -/
theorem cell13_meet : iter 59 22660542226 = iter 59 203944880033 := by
  decide +kernel
/-- Cell 14 at j = 2401: u = 11427 + 2401*32768 = 78687395, B = 45323939602, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 45323939602 = 1 ∧ iter 137 407915456417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45323939602 ↔ P 407915456417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 67, value 46098110. -/
theorem cell14_meet : iter 67 45323939602 = iter 67 407915456417 := by
  decide +kernel
/-- Cell 16 at j = 2401: u = 27811 + 2401*131072 = 314731683, B = 181285449490, arrivals 212/212. -/
theorem cell16_arrivals :
    iter 212 181285449490 = 1 ∧ iter 212 1631569045409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 181285449490 ↔ P 1631569045409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 75706283. -/
theorem cell16_meet : iter 35 181285449490 = iter 35 1631569045409 := by
  decide +kernel
/-- Cell 17 at j = 2401: u = 224419 + 2401*262144 = 629632163, B = 362668125970, arrivals 156/156. -/
theorem cell17_arrivals :
    iter 156 362668125970 = 1 ∧ iter 156 3264013133729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362668125970 ↔ P 3264013133729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 344. -/
theorem cell17_meet : iter 133 362668125970 = iter 133 3264013133729 := by
  decide +kernel
/-- Cell 18 at j = 2401: u = 93347 + 2401*524288 = 1258908835, B = 725131489042, arrivals 187/225. -/
theorem cell18_arrivals :
    iter 187 725131489042 = 1 ∧ iter 225 6526183401377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 725131489042 ↔ P 6526183401377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 224, value 2. -/
theorem cell18_meet : iter 224 725131489042 = iter 224 6526183401377 := by
  decide +kernel
/-- Cell 28 at j = 2401: u = 409824419 + 2401*452984832 = 1088026406051, B = 626703209885458, arrivals 214/219. -/
theorem cell28_arrivals :
    iter 214 626703209885458 = 1 ∧ iter 219 5640328888969121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626703209885458 ↔ P 5640328888969121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 626703209885458 ≠ iter k 5640328888969121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2401: [2, 4, 8, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11067922 ≠ iter k 99611297 ∧
    iter k 44266258 ≠ iter k 398396321 ∧
    iter k 708325138 ≠ iter k 6374926241 ∧
    iter k 2832428818 ≠ iter k 25491859361 ∧
    iter k 626703209885458 ≠ iter k 5640328888969121 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2401
