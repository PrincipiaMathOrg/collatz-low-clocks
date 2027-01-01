set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3488.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3488, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3488 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3488.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3488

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










/-- Cell 0 at j = 3488: u = 0 + 3488*2 = 6976, B = 4018258, arrivals 187/149. -/
theorem cell0_arrivals :
    iter 187 4018258 = 1 ∧ iter 149 36164321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4018258 ↔ P 36164321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 186, value 2. -/
theorem cell0_meet : iter 186 4018258 = iter 186 36164321 := by
  decide +kernel
/-- Cell 1 at j = 3488: u = 1 + 3488*4 = 13953, B = 8037010, arrivals 169/142. -/
theorem cell1_arrivals :
    iter 169 8037010 = 1 ∧ iter 142 72333089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8037010 ↔ P 72333089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8037010 ≠ iter k 72333089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3488: u = 7 + 3488*8 = 27911, B = 16076818, arrivals 94/132. -/
theorem cell2_arrivals :
    iter 94 16076818 = 1 ∧ iter 132 144691361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16076818 ↔ P 144691361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 131, value 2. -/
theorem cell2_meet : iter 131 16076818 = iter 131 144691361 := by
  decide +kernel
/-- Cell 3 at j = 3488: u = 11 + 3488*16 = 55819, B = 32151826, arrivals 98/163. -/
theorem cell3_arrivals :
    iter 98 32151826 = 1 ∧ iter 163 289366433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32151826 ↔ P 289366433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32151826 ≠ iter k 289366433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3488: u = 19 + 3488*32 = 111635, B = 64301842, arrivals 218/218. -/
theorem cell4_arrivals :
    iter 218 64301842 = 1 ∧ iter 218 578716577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64301842 ↔ P 578716577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 53, value 13228616. -/
theorem cell4_meet : iter 53 64301842 = iter 53 578716577 := by
  decide +kernel
/-- Cell 5 at j = 3488: u = 3 + 3488*64 = 223235, B = 128583442, arrivals 173/173. -/
theorem cell5_arrivals :
    iter 173 128583442 = 1 ∧ iter 173 1157250977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128583442 ↔ P 1157250977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 73314983. -/
theorem cell5_meet : iter 23 128583442 = iter 23 1157250977 := by
  decide +kernel
/-- Cell 6 at j = 3488: u = 99 + 3488*128 = 446563, B = 257220370, arrivals 231/128. -/
theorem cell6_arrivals :
    iter 231 257220370 = 1 ∧ iter 128 2314983329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257220370 ↔ P 2314983329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 257220370 ≠ iter k 2314983329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3488: u = 35 + 3488*256 = 892963, B = 514346770, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 514346770 = 1 ∧ iter 175 4629120929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514346770 ↔ P 4629120929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51492755. -/
theorem cell7_meet : iter 16 514346770 = iter 16 4629120929 := by
  decide +kernel
/-- Cell 8 at j = 3488: u = 419 + 3488*512 = 1786275, B = 1028894482, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1028894482 = 1 ∧ iter 157 9260050337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1028894482 ↔ P 9260050337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 77254220. -/
theorem cell8_meet : iter 18 1028894482 = iter 18 9260050337 := by
  decide +kernel
/-- Cell 9 at j = 3488: u = 675 + 3488*1024 = 3572387, B = 2057694994, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 2057694994 = 1 ∧ iter 169 18519254945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2057694994 ↔ P 18519254945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 31043. -/
theorem cell9_meet : iter 81 2057694994 = iter 81 18519254945 := by
  decide +kernel
/-- Cell 10 at j = 3488: u = 163 + 3488*2048 = 7143587, B = 4114706194, arrivals 159/159. -/
theorem cell10_arrivals :
    iter 159 4114706194 = 1 ∧ iter 159 37032355745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4114706194 ↔ P 37032355745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 533. -/
theorem cell10_meet : iter 137 4114706194 = iter 137 37032355745 := by
  decide +kernel
/-- Cell 11 at j = 3488: u = 1187 + 3488*4096 = 14288035, B = 8229908242, arrivals 171/179. -/
theorem cell11_arrivals :
    iter 171 8229908242 = 1 ∧ iter 179 74069174177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8229908242 ↔ P 74069174177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8229908242 = iter 178 74069174177 := by
  decide +kernel
/-- Cell 12 at j = 3488: u = 7331 + 3488*8192 = 28581027, B = 16462671634, arrivals 142/199. -/
theorem cell12_arrivals :
    iter 142 16462671634 = 1 ∧ iter 199 148164044705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16462671634 ↔ P 148164044705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16462671634 ≠ iter k 148164044705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3488: u = 3235 + 3488*16384 = 57150627, B = 32918761234, arrivals 162/238. -/
theorem cell13_arrivals :
    iter 162 32918761234 = 1 ∧ iter 238 296268851105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32918761234 ↔ P 296268851105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 237, value 2. -/
theorem cell13_meet : iter 237 32918761234 = iter 237 296268851105 := by
  decide +kernel
/-- Cell 14 at j = 3488: u = 11427 + 3488*32768 = 114306211, B = 65840377618, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 65840377618 = 1 ∧ iter 155 592563398561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65840377618 ↔ P 592563398561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 34, value 164972873. -/
theorem cell14_meet : iter 34 65840377618 = iter 34 592563398561 := by
  decide +kernel
/-- Cell 16 at j = 3488: u = 27811 + 3488*131072 = 457206947, B = 263351201554, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 263351201554 = 1 ∧ iter 184 2370160813985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263351201554 ↔ P 2370160813985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 99091613. -/
theorem cell16_meet : iter 51 263351201554 = iter 51 2370160813985 := by
  decide +kernel
/-- Cell 17 at j = 3488: u = 224419 + 3488*262144 = 914582691, B = 526799630098, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 526799630098 = 1 ∧ iter 169 4741196670881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526799630098 ↔ P 4741196670881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 125, value 42527. -/
theorem cell17_meet : iter 125 526799630098 = iter 125 4741196670881 := by
  decide +kernel
/-- Cell 18 at j = 3488: u = 93347 + 3488*524288 = 1828809891, B = 1053394497298, arrivals 243/243. -/
theorem cell18_arrivals :
    iter 243 1053394497298 = 1 ∧ iter 243 9480550475681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053394497298 ↔ P 9480550475681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 83607734. -/
theorem cell18_meet : iter 58 1053394497298 = iter 58 9480550475681 := by
  decide +kernel
/-- Cell 28 at j = 3488: u = 409824419 + 3488*452984832 = 1580420918435, B = 910322449018642, arrivals 175/175. -/
theorem cell28_arrivals :
    iter 175 910322449018642 = 1 ∧ iter 175 8192902041167777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 910322449018642 ↔ P 8192902041167777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 42, value 240568784885. -/
theorem cell28_meet : iter 42 910322449018642 = iter 42 8192902041167777 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3488: [1, 3, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8037010 ≠ iter k 72333089 ∧
    iter k 32151826 ≠ iter k 289366433 ∧
    iter k 257220370 ≠ iter k 2314983329 ∧
    iter k 16462671634 ≠ iter k 148164044705 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3488
