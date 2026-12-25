set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1249.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1249, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1249 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1249.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1249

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










/-- Cell 0 at j = 1249: u = 0 + 1249*2 = 2498, B = 1438930, arrivals 73/176. -/
theorem cell0_arrivals :
    iter 73 1438930 = 1 ∧ iter 176 12950369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1438930 ↔ P 12950369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1438930 ≠ iter k 12950369 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1249: u = 1 + 1249*4 = 4997, B = 2878354, arrivals 66/177. -/
theorem cell1_arrivals :
    iter 66 2878354 = 1 ∧ iter 177 25905185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2878354 ↔ P 25905185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2878354 ≠ iter k 25905185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1249: u = 7 + 1249*8 = 9999, B = 5759506, arrivals 75/132. -/
theorem cell2_arrivals :
    iter 75 5759506 = 1 ∧ iter 132 51835553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5759506 ↔ P 51835553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5759506 ≠ iter k 51835553 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1249: u = 11 + 1249*16 = 19995, B = 11517202, arrivals 133/179. -/
theorem cell3_arrivals :
    iter 133 11517202 = 1 ∧ iter 179 103654817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11517202 ↔ P 103654817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 11517202 = iter 178 103654817 := by
  decide +kernel
/-- Cell 4 at j = 1249: u = 19 + 1249*32 = 39987, B = 23032594, arrivals 180/180. -/
theorem cell4_arrivals :
    iter 180 23032594 = 1 ∧ iter 180 207293345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23032594 ↔ P 207293345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 71, value 118595. -/
theorem cell4_meet : iter 71 23032594 = iter 71 207293345 := by
  decide +kernel
/-- Cell 5 at j = 1249: u = 3 + 1249*64 = 79939, B = 46044946, arrivals 143/116. -/
theorem cell5_arrivals :
    iter 143 46044946 = 1 ∧ iter 116 414404513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46044946 ↔ P 414404513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46044946 ≠ iter k 414404513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1249: u = 99 + 1249*128 = 159971, B = 92143378, arrivals 155/155. -/
theorem cell6_arrivals :
    iter 155 92143378 = 1 ∧ iter 155 829290401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92143378 ↔ P 829290401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 438311. -/
theorem cell6_meet : iter 41 92143378 = iter 41 829290401 := by
  decide +kernel
/-- Cell 7 at j = 1249: u = 35 + 1249*256 = 319779, B = 184192786, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 184192786 = 1 ∧ iter 118 1657735073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184192786 ↔ P 1657735073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 27660116. -/
theorem cell7_meet : iter 17 184192786 = iter 17 1657735073 := by
  decide +kernel
/-- Cell 8 at j = 1249: u = 419 + 1249*512 = 639907, B = 368586514, arrivals 138/89. -/
theorem cell8_arrivals :
    iter 138 368586514 = 1 ∧ iter 89 3317278625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368586514 ↔ P 3317278625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 368586514 ≠ iter k 3317278625 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1249: u = 675 + 1249*1024 = 1279651, B = 737079058, arrivals 158/158. -/
theorem cell9_arrivals :
    iter 158 737079058 = 1 ∧ iter 158 6633711521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 737079058 ↔ P 6633711521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 46695953. -/
theorem cell9_meet : iter 23 737079058 = iter 23 6633711521 := by
  decide +kernel
/-- Cell 10 at j = 1249: u = 163 + 1249*2048 = 2558115, B = 1473474322, arrivals 148/143. -/
theorem cell10_arrivals :
    iter 148 1473474322 = 1 ∧ iter 143 13261268897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1473474322 ↔ P 13261268897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1473474322 ≠ iter k 13261268897 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1249: u = 1187 + 1249*4096 = 5117091, B = 2947444498, arrivals 187/187. -/
theorem cell11_arrivals :
    iter 187 2947444498 = 1 ∧ iter 187 26527000481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2947444498 ↔ P 26527000481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 86, value 4169. -/
theorem cell11_meet : iter 86 2947444498 = iter 86 26527000481 := by
  decide +kernel
/-- Cell 12 at j = 1249: u = 7331 + 1249*8192 = 10239139, B = 5897744146, arrivals 93/161. -/
theorem cell12_arrivals :
    iter 93 5897744146 = 1 ∧ iter 161 53079697313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5897744146 ↔ P 53079697313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 5897744146 = iter 160 53079697313 := by
  decide +kernel
/-- Cell 13 at j = 1249: u = 3235 + 1249*16384 = 20466851, B = 11788906258, arrivals 189/189. -/
theorem cell13_arrivals :
    iter 189 11788906258 = 1 ∧ iter 189 106100156321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11788906258 ↔ P 106100156321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 2957222. -/
theorem cell13_meet : iter 50 11788906258 = iter 50 106100156321 := by
  decide +kernel
/-- Cell 14 at j = 1249: u = 11427 + 1249*32768 = 40938659, B = 23580667666, arrivals 231/144. -/
theorem cell14_arrivals :
    iter 231 23580667666 = 1 ∧ iter 144 212226008993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23580667666 ↔ P 212226008993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23580667666 ≠ iter k 212226008993 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1249: u = 27811 + 1249*131072 = 163736739, B = 94312361746, arrivals 97/97. -/
theorem cell16_arrivals :
    iter 97 94312361746 = 1 ∧ iter 97 848811255713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94312361746 ↔ P 848811255713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 78771224. -/
theorem cell16_meet : iter 34 94312361746 = iter 34 848811255713 := by
  decide +kernel
/-- Cell 17 at j = 1249: u = 224419 + 1249*262144 = 327642275, B = 188721950482, arrivals 155/239. -/
theorem cell17_arrivals :
    iter 155 188721950482 = 1 ∧ iter 239 1698497554337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188721950482 ↔ P 1698497554337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 238, value 2. -/
theorem cell17_meet : iter 238 188721950482 = iter 238 1698497554337 := by
  decide +kernel
/-- Cell 18 at j = 1249: u = 93347 + 1249*524288 = 654929059, B = 377239138066, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 377239138066 = 1 ∧ iter 194 3395152242593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377239138066 ↔ P 3395152242593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 112, value 470. -/
theorem cell18_meet : iter 112 377239138066 = iter 112 3395152242593 := by
  decide +kernel
/-- Cell 28 at j = 1249: u = 409824419 + 1249*452984832 = 566187879587, B = 326124218642194, arrivals 245/256. -/
theorem cell28_arrivals :
    iter 245 326124218642194 = 1 ∧ iter 256 2935117967779745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326124218642194 ↔ P 2935117967779745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 326124218642194 ≠ iter k 2935117967779745 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1249: [0, 1, 2, 5, 8, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1438930 ≠ iter k 12950369 ∧
    iter k 2878354 ≠ iter k 25905185 ∧
    iter k 5759506 ≠ iter k 51835553 ∧
    iter k 46044946 ≠ iter k 414404513 ∧
    iter k 368586514 ≠ iter k 3317278625 ∧
    iter k 1473474322 ≠ iter k 13261268897 ∧
    iter k 23580667666 ≠ iter k 212226008993 ∧
    iter k 326124218642194 ≠ iter k 2935117967779745 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1249
