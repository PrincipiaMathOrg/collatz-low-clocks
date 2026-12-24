set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2512.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2512, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2512 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2512.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2512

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










/-- Cell 0 at j = 2512: u = 0 + 2512*2 = 5024, B = 2893906, arrivals 112/120. -/
theorem cell0_arrivals :
    iter 112 2893906 = 1 ∧ iter 120 26045153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2893906 ↔ P 26045153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 2893906 = iter 119 26045153 := by
  decide +kernel
/-- Cell 1 at j = 2512: u = 1 + 2512*4 = 10049, B = 5788306, arrivals 140/51. -/
theorem cell1_arrivals :
    iter 140 5788306 = 1 ∧ iter 51 52094753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5788306 ↔ P 52094753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5788306 ≠ iter k 52094753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2512: u = 7 + 2512*8 = 20103, B = 11579410, arrivals 84/141. -/
theorem cell2_arrivals :
    iter 84 11579410 = 1 ∧ iter 141 104214689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11579410 ↔ P 104214689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11579410 ≠ iter k 104214689 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2512: u = 11 + 2512*16 = 40203, B = 23157010, arrivals 142/161. -/
theorem cell3_arrivals :
    iter 142 23157010 = 1 ∧ iter 161 208413089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23157010 ↔ P 208413089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23157010 ≠ iter k 208413089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2512: u = 19 + 2512*32 = 80403, B = 46312210, arrivals 219/219. -/
theorem cell4_arrivals :
    iter 219 46312210 = 1 ∧ iter 219 416809889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46312210 ↔ P 416809889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 67, value 141311. -/
theorem cell4_meet : iter 67 46312210 = iter 67 416809889 := by
  decide +kernel
/-- Cell 5 at j = 2512: u = 3 + 2512*64 = 160771, B = 92604178, arrivals 117/125. -/
theorem cell5_arrivals :
    iter 117 92604178 = 1 ∧ iter 125 833437601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92604178 ↔ P 833437601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 92604178 = iter 124 833437601 := by
  decide +kernel
/-- Cell 6 at j = 2512: u = 99 + 2512*128 = 321635, B = 185261842, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 185261842 = 1 ∧ iter 126 1667356577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185261842 ↔ P 1667356577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 49, value 836507. -/
theorem cell6_meet : iter 49 185261842 = iter 49 1667356577 := by
  decide +kernel
/-- Cell 7 at j = 2512: u = 35 + 2512*256 = 643107, B = 370429714, arrivals 184/184. -/
theorem cell7_arrivals :
    iter 184 370429714 = 1 ∧ iter 184 3333867425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 370429714 ↔ P 3333867425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37084799. -/
theorem cell7_meet : iter 16 370429714 = iter 16 3333867425 := by
  decide +kernel
/-- Cell 8 at j = 2512: u = 419 + 2512*512 = 1286563, B = 741060370, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 741060370 = 1 ∧ iter 155 6669543329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 741060370 ↔ P 6669543329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 55642286. -/
theorem cell8_meet : iter 18 741060370 = iter 18 6669543329 := by
  decide +kernel
/-- Cell 9 at j = 2512: u = 675 + 2512*1024 = 2572963, B = 1482026770, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1482026770 = 1 ∧ iter 129 13338240929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1482026770 ↔ P 13338240929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 1856720. -/
theorem cell9_meet : iter 35 1482026770 = iter 35 13338240929 := by
  decide +kernel
/-- Cell 10 at j = 2512: u = 163 + 2512*2048 = 5144739, B = 2963369746, arrivals 60/160. -/
theorem cell10_arrivals :
    iter 60 2963369746 = 1 ∧ iter 160 26670327713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2963369746 ↔ P 26670327713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2963369746 = iter 159 26670327713 := by
  decide +kernel
/-- Cell 11 at j = 2512: u = 1187 + 2512*4096 = 10290339, B = 5927235346, arrivals 188/115. -/
theorem cell11_arrivals :
    iter 188 5927235346 = 1 ∧ iter 115 53345118113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5927235346 ↔ P 53345118113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5927235346 ≠ iter k 53345118113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2512: u = 7331 + 2512*8192 = 20585635, B = 11857325842, arrivals 151/116. -/
theorem cell12_arrivals :
    iter 151 11857325842 = 1 ∧ iter 116 106715932577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11857325842 ↔ P 106715932577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11857325842 ≠ iter k 106715932577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2512: u = 3235 + 2512*16384 = 41159843, B = 23708069650, arrivals 190/190. -/
theorem cell13_arrivals :
    iter 190 23708069650 = 1 ∧ iter 190 213372626849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23708069650 ↔ P 213372626849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 38, value 300733256. -/
theorem cell13_meet : iter 38 23708069650 = iter 38 213372626849 := by
  decide +kernel
/-- Cell 14 at j = 2512: u = 11427 + 2512*32768 = 82324643, B = 47418994450, arrivals 191/164. -/
theorem cell14_arrivals :
    iter 191 47418994450 = 1 ∧ iter 164 426770950049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47418994450 ↔ P 426770950049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47418994450 ≠ iter k 426770950049 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2512: u = 27811 + 2512*131072 = 329280675, B = 189665668882, arrivals 120/285. -/
theorem cell16_arrivals :
    iter 120 189665668882 = 1 ∧ iter 285 1706991019937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189665668882 ↔ P 1706991019937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 189665668882 ≠ iter k 1706991019937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2512: u = 224419 + 2512*262144 = 658730147, B = 379428564754, arrivals 156/183. -/
theorem cell17_arrivals :
    iter 156 379428564754 = 1 ∧ iter 183 3414857082785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379428564754 ↔ P 3414857082785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 379428564754 ≠ iter k 3414857082785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2512: u = 93347 + 2512*524288 = 1317104803, B = 758652366610, arrivals 103/168. -/
theorem cell18_arrivals :
    iter 103 758652366610 = 1 ∧ iter 168 6827871299489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758652366610 ↔ P 6827871299489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 758652366610 ≠ iter k 6827871299489 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2512: u = 409824419 + 2512*452984832 = 1138307722403, B = 655665248104210, arrivals 181/303. -/
theorem cell28_arrivals :
    iter 181 655665248104210 = 1 ∧ iter 303 5900987232937889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655665248104210 ↔ P 5900987232937889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 302, value 2. -/
theorem cell28_meet : iter 302 655665248104210 = iter 302 5900987232937889 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2512: [1, 2, 3, 11, 12, 14, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5788306 ≠ iter k 52094753 ∧
    iter k 11579410 ≠ iter k 104214689 ∧
    iter k 23157010 ≠ iter k 208413089 ∧
    iter k 5927235346 ≠ iter k 53345118113 ∧
    iter k 11857325842 ≠ iter k 106715932577 ∧
    iter k 47418994450 ≠ iter k 426770950049 ∧
    iter k 189665668882 ≠ iter k 1706991019937 ∧
    iter k 379428564754 ≠ iter k 3414857082785 ∧
    iter k 758652366610 ≠ iter k 6827871299489 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2512
