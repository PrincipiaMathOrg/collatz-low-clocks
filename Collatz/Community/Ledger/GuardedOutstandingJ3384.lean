set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3384.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3384, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3384 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3384.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3384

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










/-- Cell 0 at j = 3384: u = 0 + 3384*2 = 6768, B = 3898450, arrivals 103/84. -/
theorem cell0_arrivals :
    iter 103 3898450 = 1 ∧ iter 84 35086049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3898450 ↔ P 35086049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3898450 ≠ iter k 35086049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3384: u = 1 + 3384*4 = 13537, B = 7797394, arrivals 104/104. -/
theorem cell1_arrivals :
    iter 104 7797394 = 1 ∧ iter 104 70176545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7797394 ↔ P 70176545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 117227. -/
theorem cell1_meet : iter 33 7797394 = iter 33 70176545 := by
  decide +kernel
/-- Cell 2 at j = 3384: u = 7 + 3384*8 = 27079, B = 15597586, arrivals 51/181. -/
theorem cell2_arrivals :
    iter 51 15597586 = 1 ∧ iter 181 140378273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15597586 ↔ P 140378273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 180, value 2. -/
theorem cell2_meet : iter 180 15597586 = iter 180 140378273 := by
  decide +kernel
/-- Cell 3 at j = 3384: u = 11 + 3384*16 = 54155, B = 31193362, arrivals 120/120. -/
theorem cell3_arrivals :
    iter 120 31193362 = 1 ∧ iter 120 280740257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31193362 ↔ P 280740257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 59, value 100271. -/
theorem cell3_meet : iter 59 31193362 = iter 59 280740257 := by
  decide +kernel
/-- Cell 4 at j = 3384: u = 19 + 3384*32 = 108307, B = 62384914, arrivals 121/153. -/
theorem cell4_arrivals :
    iter 121 62384914 = 1 ∧ iter 153 561464225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62384914 ↔ P 561464225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 62384914 = iter 152 561464225 := by
  decide +kernel
/-- Cell 5 at j = 3384: u = 3 + 3384*64 = 216579, B = 124749586, arrivals 173/211. -/
theorem cell5_arrivals :
    iter 173 124749586 = 1 ∧ iter 211 1122746273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124749586 ↔ P 1122746273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 210, value 2. -/
theorem cell5_meet : iter 210 124749586 = iter 210 1122746273 := by
  decide +kernel
/-- Cell 6 at j = 3384: u = 99 + 3384*128 = 433251, B = 249552658, arrivals 258/109. -/
theorem cell6_arrivals :
    iter 258 249552658 = 1 ∧ iter 109 2245973921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249552658 ↔ P 2245973921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 249552658 ≠ iter k 2245973921 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3384: u = 35 + 3384*256 = 866339, B = 499011346, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 499011346 = 1 ∧ iter 156 4491102113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 499011346 ↔ P 4491102113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 49957481. -/
theorem cell7_meet : iter 16 499011346 = iter 16 4491102113 := by
  decide +kernel
/-- Cell 8 at j = 3384: u = 419 + 3384*512 = 1733027, B = 998223634, arrivals 149/149. -/
theorem cell8_arrivals :
    iter 149 998223634 = 1 ∧ iter 149 8984012705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998223634 ↔ P 8984012705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 74951309. -/
theorem cell8_meet : iter 18 998223634 = iter 18 8984012705 := by
  decide +kernel
/-- Cell 9 at j = 3384: u = 675 + 3384*1024 = 3465891, B = 1996353298, arrivals 74/253. -/
theorem cell9_arrivals :
    iter 74 1996353298 = 1 ∧ iter 253 17967179681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1996353298 ↔ P 17967179681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1996353298 ≠ iter k 17967179681 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3384: u = 163 + 3384*2048 = 6930595, B = 3992022802, arrivals 78/216. -/
theorem cell10_arrivals :
    iter 78 3992022802 = 1 ∧ iter 216 35928205217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3992022802 ↔ P 35928205217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 3992022802 = iter 215 35928205217 := by
  decide +kernel
/-- Cell 11 at j = 3384: u = 1187 + 3384*4096 = 13862051, B = 7984541458, arrivals 217/217. -/
theorem cell11_arrivals :
    iter 217 7984541458 = 1 ∧ iter 217 71860873121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7984541458 ↔ P 71860873121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 80025833. -/
theorem cell11_meet : iter 32 7984541458 = iter 32 71860873121 := by
  decide +kernel
/-- Cell 12 at j = 3384: u = 7331 + 3384*8192 = 27729059, B = 15971938066, arrivals 129/191. -/
theorem cell12_arrivals :
    iter 129 15971938066 = 1 ∧ iter 191 143747442593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15971938066 ↔ P 143747442593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15971938066 = iter 190 143747442593 := by
  decide +kernel
/-- Cell 13 at j = 3384: u = 3235 + 3384*16384 = 55446691, B = 31937294098, arrivals 81/154. -/
theorem cell13_arrivals :
    iter 81 31937294098 = 1 ∧ iter 154 287435646881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31937294098 ↔ P 287435646881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31937294098 ≠ iter k 287435646881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3384: u = 11427 + 3384*32768 = 110898339, B = 63877443346, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 63877443346 = 1 ∧ iter 182 574896990113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63877443346 ↔ P 574896990113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 48, value 7121564. -/
theorem cell14_meet : iter 48 63877443346 = iter 48 574896990113 := by
  decide +kernel
/-- Cell 16 at j = 3384: u = 27811 + 3384*131072 = 443575459, B = 255499464466, arrivals 165/165. -/
theorem cell16_arrivals :
    iter 165 255499464466 = 1 ∧ iter 165 2299495180193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255499464466 ↔ P 2299495180193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 320095982. -/
theorem cell16_meet : iter 35 255499464466 = iter 35 2299495180193 := by
  decide +kernel
/-- Cell 17 at j = 3384: u = 224419 + 3384*262144 = 887319715, B = 511096155922, arrivals 223/204. -/
theorem cell17_arrivals :
    iter 223 511096155922 = 1 ∧ iter 204 4599865403297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511096155922 ↔ P 4599865403297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 511096155922 ≠ iter k 4599865403297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3384: u = 93347 + 3384*524288 = 1774283939, B = 1021987548946, arrivals 135/167. -/
theorem cell18_arrivals :
    iter 135 1021987548946 = 1 ∧ iter 167 9197887940513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1021987548946 ↔ P 9197887940513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1021987548946 = iter 166 9197887940513 := by
  decide +kernel
/-- Cell 28 at j = 3384: u = 409824419 + 3384*452984832 = 1533310495907, B = 883186845642514, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 883186845642514 = 1 ∧ iter 267 7948681610782625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 883186845642514 ↔ P 7948681610782625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 77799240812. -/
theorem cell28_meet : iter 42 883186845642514 = iter 42 7948681610782625 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3384: [0, 6, 9, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3898450 ≠ iter k 35086049 ∧
    iter k 249552658 ≠ iter k 2245973921 ∧
    iter k 1996353298 ≠ iter k 17967179681 ∧
    iter k 31937294098 ≠ iter k 287435646881 ∧
    iter k 511096155922 ≠ iter k 4599865403297 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3384
