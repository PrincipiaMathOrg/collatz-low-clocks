set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4098.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4098, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4098 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4098.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4098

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










/-- Cell 0 at j = 4098: u = 0 + 4098*2 = 8196, B = 4720978, arrivals 89/89. -/
theorem cell0_arrivals :
    iter 89 4720978 = 1 ∧ iter 89 42488801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4720978 ↔ P 42488801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 141950. -/
theorem cell0_meet : iter 32 4720978 = iter 32 42488801 := by
  decide +kernel
/-- Cell 1 at j = 4098: u = 1 + 4098*4 = 16393, B = 9442450, arrivals 71/90. -/
theorem cell1_arrivals :
    iter 71 9442450 = 1 ∧ iter 90 84982049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9442450 ↔ P 84982049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9442450 ≠ iter k 84982049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4098: u = 7 + 4098*8 = 32791, B = 18887698, arrivals 56/110. -/
theorem cell2_arrivals :
    iter 56 18887698 = 1 ∧ iter 110 169989281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18887698 ↔ P 169989281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 18887698 = iter 109 169989281 := by
  decide +kernel
/-- Cell 3 at j = 4098: u = 11 + 4098*16 = 65579, B = 37773586, arrivals 149/111. -/
theorem cell3_arrivals :
    iter 149 37773586 = 1 ∧ iter 111 339962273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37773586 ↔ P 339962273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 148, value 2. -/
theorem cell3_meet : iter 148 37773586 = iter 148 339962273 := by
  decide +kernel
/-- Cell 4 at j = 4098: u = 19 + 4098*32 = 131155, B = 75545362, arrivals 93/196. -/
theorem cell4_arrivals :
    iter 93 75545362 = 1 ∧ iter 196 679908257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75545362 ↔ P 679908257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 75545362 ≠ iter k 679908257 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 4098: u = 3 + 4098*64 = 262275, B = 151070482, arrivals 132/197. -/
theorem cell5_arrivals :
    iter 132 151070482 = 1 ∧ iter 197 1359634337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151070482 ↔ P 1359634337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 151070482 ≠ iter k 1359634337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4098: u = 99 + 4098*128 = 524643, B = 302194450, arrivals 198/198. -/
theorem cell6_arrivals :
    iter 198 302194450 = 1 ∧ iter 198 2719750049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302194450 ↔ P 2719750049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 413995394. -/
theorem cell6_meet : iter 36 302194450 = iter 36 2719750049 := by
  decide +kernel
/-- Cell 7 at j = 4098: u = 35 + 4098*256 = 1049123, B = 604294930, arrivals 207/115. -/
theorem cell7_arrivals :
    iter 207 604294930 = 1 ∧ iter 115 5438654369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604294930 ↔ P 5438654369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 206, value 2. -/
theorem cell7_meet : iter 206 604294930 = iter 206 5438654369 := by
  decide +kernel
/-- Cell 8 at j = 4098: u = 419 + 4098*512 = 2098595, B = 1208790802, arrivals 97/192. -/
theorem cell8_arrivals :
    iter 97 1208790802 = 1 ∧ iter 192 10879117217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1208790802 ↔ P 10879117217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1208790802 ≠ iter k 10879117217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 4098: u = 675 + 4098*1024 = 4197027, B = 2417487634, arrivals 182/247. -/
theorem cell9_arrivals :
    iter 182 2417487634 = 1 ∧ iter 247 21757388705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2417487634 ↔ P 21757388705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2417487634 ≠ iter k 21757388705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 4098: u = 163 + 4098*2048 = 8392867, B = 4834291474, arrivals 137/183. -/
theorem cell10_arrivals :
    iter 137 4834291474 = 1 ∧ iter 183 43508623265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4834291474 ↔ P 43508623265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 4834291474 = iter 182 43508623265 := by
  decide +kernel
/-- Cell 11 at j = 4098: u = 1187 + 4098*4096 = 16786595, B = 9669078802, arrivals 203/165. -/
theorem cell11_arrivals :
    iter 203 9669078802 = 1 ∧ iter 165 87021709217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9669078802 ↔ P 87021709217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 202, value 2. -/
theorem cell11_meet : iter 202 9669078802 = iter 202 87021709217 := by
  decide +kernel
/-- Cell 12 at j = 4098: u = 7331 + 4098*8192 = 33578147, B = 19341012754, arrivals 101/101. -/
theorem cell12_arrivals :
    iter 101 19341012754 = 1 ∧ iter 101 174069114785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19341012754 ↔ P 174069114785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 48, value 6468869. -/
theorem cell12_meet : iter 48 19341012754 = iter 48 174069114785 := by
  decide +kernel
/-- Cell 13 at j = 4098: u = 3235 + 4098*16384 = 67144867, B = 38675443474, arrivals 167/167. -/
theorem cell13_arrivals :
    iter 167 38675443474 = 1 ∧ iter 167 348078991265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38675443474 ↔ P 348078991265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 140, value 209. -/
theorem cell13_meet : iter 140 38675443474 = iter 140 348078991265 := by
  decide +kernel
/-- Cell 14 at j = 4098: u = 11427 + 4098*32768 = 134294691, B = 77353742098, arrivals 133/282. -/
theorem cell14_arrivals :
    iter 133 77353742098 = 1 ∧ iter 282 696183678881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77353742098 ↔ P 696183678881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 77353742098 ≠ iter k 696183678881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4098: u = 27811 + 4098*131072 = 537160867, B = 309404659474, arrivals 208/208. -/
theorem cell16_arrivals :
    iter 208 309404659474 = 1 ∧ iter 208 2784641935265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 309404659474 ↔ P 2784641935265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 459413012. -/
theorem cell16_meet : iter 30 309404659474 = iter 30 2784641935265 := by
  decide +kernel
/-- Cell 17 at j = 4098: u = 224419 + 4098*262144 = 1074490531, B = 618906545938, arrivals 209/201. -/
theorem cell17_arrivals :
    iter 209 618906545938 = 1 ∧ iter 201 5570158913441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618906545938 ↔ P 5570158913441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 208, value 2. -/
theorem cell17_meet : iter 208 618906545938 = iter 208 5570158913441 := by
  decide +kernel
/-- Cell 18 at j = 4098: u = 93347 + 4098*524288 = 2148625571, B = 1237608328978, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 1237608328978 = 1 ∧ iter 172 11138474960801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1237608328978 ↔ P 11138474960801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 209. -/
theorem cell18_meet : iter 145 1237608328978 = iter 145 11138474960801 := by
  decide +kernel
/-- Cell 28 at j = 4098: u = 409824419 + 4098*452984832 = 1856741665955, B = 1069483199590162, arrivals 291/207. -/
theorem cell28_arrivals :
    iter 291 1069483199590162 = 1 ∧ iter 207 9625348796311457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069483199590162 ↔ P 9625348796311457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 290, value 2. -/
theorem cell28_meet : iter 290 1069483199590162 = iter 290 9625348796311457 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4098: [1, 4, 5, 8, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9442450 ≠ iter k 84982049 ∧
    iter k 75545362 ≠ iter k 679908257 ∧
    iter k 151070482 ≠ iter k 1359634337 ∧
    iter k 1208790802 ≠ iter k 10879117217 ∧
    iter k 2417487634 ≠ iter k 21757388705 ∧
    iter k 77353742098 ≠ iter k 696183678881 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ4098
