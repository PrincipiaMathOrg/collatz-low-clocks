set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 532.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 532, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 532 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 532.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ532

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










/-- Cell 0 at j = 532: u = 0 + 532*2 = 1064, B = 612946, arrivals 132/132. -/
theorem cell0_arrivals :
    iter 132 612946 = 1 ∧ iter 132 5516513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 612946 ↔ P 5516513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 5690. -/
theorem cell0_meet : iter 86 612946 = iter 86 5516513 := by
  decide +kernel
/-- Cell 1 at j = 532: u = 1 + 532*4 = 2129, B = 1226386, arrivals 106/171. -/
theorem cell1_arrivals :
    iter 106 1226386 = 1 ∧ iter 171 11037473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1226386 ↔ P 11037473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1226386 ≠ iter k 11037473 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 532: u = 7 + 532*8 = 4263, B = 2455570, arrivals 134/110. -/
theorem cell2_arrivals :
    iter 134 2455570 = 1 ∧ iter 110 22100129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2455570 ↔ P 22100129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 2455570 = iter 133 22100129 := by
  decide +kernel
/-- Cell 3 at j = 532: u = 11 + 532*16 = 8523, B = 4909330, arrivals 200/70. -/
theorem cell3_arrivals :
    iter 200 4909330 = 1 ∧ iter 70 44183969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4909330 ↔ P 44183969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 199, value 2. -/
theorem cell3_meet : iter 199 4909330 = iter 199 44183969 := by
  decide +kernel
/-- Cell 4 at j = 532: u = 19 + 532*32 = 17043, B = 9816850, arrivals 128/98. -/
theorem cell4_arrivals :
    iter 128 9816850 = 1 ∧ iter 98 88351649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9816850 ↔ P 88351649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 127, value 2. -/
theorem cell4_meet : iter 127 9816850 = iter 127 88351649 := by
  decide +kernel
/-- Cell 5 at j = 532: u = 3 + 532*64 = 34051, B = 19613458, arrivals 148/137. -/
theorem cell5_arrivals :
    iter 148 19613458 = 1 ∧ iter 137 176521121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19613458 ↔ P 176521121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19613458 ≠ iter k 176521121 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 532: u = 99 + 532*128 = 68195, B = 39280402, arrivals 176/176. -/
theorem cell6_arrivals :
    iter 176 39280402 = 1 ∧ iter 176 353523617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39280402 ↔ P 353523617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 466598. -/
theorem cell6_meet : iter 27 39280402 = iter 27 353523617 := by
  decide +kernel
/-- Cell 7 at j = 532: u = 35 + 532*256 = 136227, B = 78466834, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 78466834 = 1 ∧ iter 101 706201505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78466834 ↔ P 706201505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 7855544. -/
theorem cell7_meet : iter 16 78466834 = iter 16 706201505 := by
  decide +kernel
/-- Cell 8 at j = 532: u = 419 + 532*512 = 272803, B = 157134610, arrivals 178/178. -/
theorem cell8_arrivals :
    iter 178 157134610 = 1 ∧ iter 178 1414211489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157134610 ↔ P 1414211489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 53, value 44345. -/
theorem cell8_meet : iter 53 157134610 = iter 53 1414211489 := by
  decide +kernel
/-- Cell 9 at j = 532: u = 675 + 532*1024 = 545443, B = 314175250, arrivals 103/103. -/
theorem cell9_arrivals :
    iter 103 314175250 = 1 ∧ iter 103 2827577249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314175250 ↔ P 2827577249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 7463945. -/
theorem cell9_meet : iter 26 314175250 = iter 26 2827577249 := by
  decide +kernel
/-- Cell 10 at j = 532: u = 163 + 532*2048 = 1089699, B = 627666706, arrivals 161/226. -/
theorem cell10_arrivals :
    iter 161 627666706 = 1 ∧ iter 226 5649000353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 627666706 ↔ P 5649000353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 627666706 ≠ iter k 5649000353 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 532: u = 1187 + 532*4096 = 2180259, B = 1255829266, arrivals 181/70. -/
theorem cell11_arrivals :
    iter 181 1255829266 = 1 ∧ iter 70 11302463393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1255829266 ↔ P 11302463393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1255829266 ≠ iter k 11302463393 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 532: u = 7331 + 532*8192 = 4365475, B = 2514513682, arrivals 144/247. -/
theorem cell12_arrivals :
    iter 144 2514513682 = 1 ∧ iter 247 22630623137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2514513682 ↔ P 22630623137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2514513682 ≠ iter k 22630623137 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 532: u = 3235 + 532*16384 = 8719523, B = 5022445330, arrivals 183/183. -/
theorem cell13_arrivals :
    iter 183 5022445330 = 1 ∧ iter 183 45202007969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5022445330 ↔ P 45202007969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 73, value 718346. -/
theorem cell13_meet : iter 73 5022445330 = iter 73 45202007969 := by
  decide +kernel
/-- Cell 14 at j = 532: u = 11427 + 532*32768 = 17444003, B = 10047745810, arrivals 146/211. -/
theorem cell14_arrivals :
    iter 146 10047745810 = 1 ∧ iter 211 90429712289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10047745810 ↔ P 90429712289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 10047745810 ≠ iter k 90429712289 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 532: u = 27811 + 532*131072 = 69758115, B = 40180674322, arrivals 148/205. -/
theorem cell16_arrivals :
    iter 148 40180674322 = 1 ∧ iter 205 361626068897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40180674322 ↔ P 361626068897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 40180674322 ≠ iter k 361626068897 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 532: u = 224419 + 532*262144 = 139685027, B = 80458575634, arrivals 111/252. -/
theorem cell17_arrivals :
    iter 111 80458575634 = 1 ∧ iter 252 724127180705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80458575634 ↔ P 724127180705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 80458575634 ≠ iter k 724127180705 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 532: u = 93347 + 532*524288 = 279014563, B = 160712388370, arrivals 112/196. -/
theorem cell18_arrivals :
    iter 112 160712388370 = 1 ∧ iter 196 1446411495329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160712388370 ↔ P 1446411495329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 160712388370 = iter 195 1446411495329 := by
  decide +kernel
/-- Cell 28 at j = 532: u = 409824419 + 532*452984832 = 241397755043, B = 139045106904850, arrivals 163/193. -/
theorem cell28_arrivals :
    iter 163 139045106904850 = 1 ∧ iter 193 1251405962143649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139045106904850 ↔ P 1251405962143649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 192, value 2. -/
theorem cell28_meet : iter 192 139045106904850 = iter 192 1251405962143649 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 532: [1, 5, 10, 11, 12, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1226386 ≠ iter k 11037473 ∧
    iter k 19613458 ≠ iter k 176521121 ∧
    iter k 627666706 ≠ iter k 5649000353 ∧
    iter k 1255829266 ≠ iter k 11302463393 ∧
    iter k 2514513682 ≠ iter k 22630623137 ∧
    iter k 10047745810 ≠ iter k 90429712289 ∧
    iter k 40180674322 ≠ iter k 361626068897 ∧
    iter k 80458575634 ≠ iter k 724127180705 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ532
