set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1015.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1015, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1015 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1015.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1015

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










/-- Cell 0 at j = 1015: u = 0 + 1015*2 = 2030, B = 1169362, arrivals 60/60. -/
theorem cell0_arrivals :
    iter 60 1169362 = 1 ∧ iter 60 10524257 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169362 ↔ P 10524257 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 41672. -/
theorem cell0_meet : iter 27 1169362 = iter 27 10524257 := by
  decide +kernel
/-- Cell 1 at j = 1015: u = 1 + 1015*4 = 4061, B = 2339218, arrivals 107/118. -/
theorem cell1_arrivals :
    iter 107 2339218 = 1 ∧ iter 118 21052961 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2339218 ↔ P 21052961 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2339218 ≠ iter k 21052961 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1015: u = 7 + 1015*8 = 8127, B = 4681234, arrivals 92/119. -/
theorem cell2_arrivals :
    iter 92 4681234 = 1 ∧ iter 119 42131105 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4681234 ↔ P 42131105 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4681234 ≠ iter k 42131105 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1015: u = 11 + 1015*16 = 16251, B = 9360658, arrivals 120/90. -/
theorem cell3_arrivals :
    iter 120 9360658 = 1 ∧ iter 90 84245921 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9360658 ↔ P 84245921 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 119, value 2. -/
theorem cell3_meet : iter 119 9360658 = iter 119 84245921 := by
  decide +kernel
/-- Cell 4 at j = 1015: u = 19 + 1015*32 = 32499, B = 18719506, arrivals 94/221. -/
theorem cell4_arrivals :
    iter 94 18719506 = 1 ∧ iter 221 168475553 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18719506 ↔ P 168475553 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18719506 ≠ iter k 168475553 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1015: u = 3 + 1015*64 = 64963, B = 37418770, arrivals 141/65. -/
theorem cell5_arrivals :
    iter 141 37418770 = 1 ∧ iter 65 336768929 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37418770 ↔ P 336768929 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 37418770 = iter 140 336768929 := by
  decide +kernel
/-- Cell 6 at j = 1015: u = 99 + 1015*128 = 130019, B = 74891026, arrivals 139/96. -/
theorem cell6_arrivals :
    iter 139 74891026 = 1 ∧ iter 96 674019233 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74891026 ↔ P 674019233 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 74891026 ≠ iter k 674019233 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1015: u = 35 + 1015*256 = 259875, B = 149688082, arrivals 159/67. -/
theorem cell7_arrivals :
    iter 159 149688082 = 1 ∧ iter 67 1347192737 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149688082 ↔ P 1347192737 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 158, value 2. -/
theorem cell7_meet : iter 158 149688082 = iter 158 1347192737 := by
  decide +kernel
/-- Cell 8 at j = 1015: u = 419 + 1015*512 = 520099, B = 299577106, arrivals 198/125. -/
theorem cell8_arrivals :
    iter 198 299577106 = 1 ∧ iter 125 2696193953 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299577106 ↔ P 2696193953 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 299577106 ≠ iter k 2696193953 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1015: u = 675 + 1015*1024 = 1040035, B = 599060242, arrivals 99/99. -/
theorem cell9_arrivals :
    iter 99 599060242 = 1 ∧ iter 99 5391542177 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599060242 ↔ P 5391542177 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 562889. -/
theorem cell9_meet : iter 37 599060242 = iter 37 5391542177 := by
  decide +kernel
/-- Cell 10 at j = 1015: u = 163 + 1015*2048 = 2078883, B = 1197436690, arrivals 127/200. -/
theorem cell10_arrivals :
    iter 127 1197436690 = 1 ∧ iter 200 10776930209 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1197436690 ↔ P 10776930209 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1197436690 ≠ iter k 10776930209 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1015: u = 1187 + 1015*4096 = 4158627, B = 2395369234, arrivals 212/196. -/
theorem cell11_arrivals :
    iter 212 2395369234 = 1 ∧ iter 196 21558323105 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2395369234 ↔ P 21558323105 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 2395369234 = iter 211 21558323105 := by
  decide +kernel
/-- Cell 12 at j = 1015: u = 7331 + 1015*8192 = 8322211, B = 4793593618, arrivals 102/240. -/
theorem cell12_arrivals :
    iter 102 4793593618 = 1 ∧ iter 240 43142342561 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4793593618 ↔ P 43142342561 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 239, value 2. -/
theorem cell12_meet : iter 239 4793593618 = iter 239 43142342561 := by
  decide +kernel
/-- Cell 13 at j = 1015: u = 3235 + 1015*16384 = 16632995, B = 9580605202, arrivals 203/195. -/
theorem cell13_arrivals :
    iter 203 9580605202 = 1 ∧ iter 195 86225446817 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9580605202 ↔ P 86225446817 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 202, value 2. -/
theorem cell13_meet : iter 202 9580605202 = iter 202 86225446817 := by
  decide +kernel
/-- Cell 14 at j = 1015: u = 11427 + 1015*32768 = 33270947, B = 19164065554, arrivals 169/169. -/
theorem cell14_arrivals :
    iter 169 19164065554 = 1 ∧ iter 169 172476589985 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19164065554 ↔ P 172476589985 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 7409009. -/
theorem cell14_meet : iter 89 19164065554 = iter 89 172476589985 := by
  decide +kernel
/-- Cell 16 at j = 1015: u = 27811 + 1015*131072 = 133065891, B = 76645953298, arrivals 152/152. -/
theorem cell16_arrivals :
    iter 152 76645953298 = 1 ∧ iter 152 689813579681 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76645953298 ↔ P 689813579681 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 96023927. -/
theorem cell16_meet : iter 35 76645953298 = iter 35 689813579681 := by
  decide +kernel
/-- Cell 17 at j = 1015: u = 224419 + 1015*262144 = 266300579, B = 153389133586, arrivals 118/134. -/
theorem cell17_arrivals :
    iter 118 153389133586 = 1 ∧ iter 134 1380502202273 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153389133586 ↔ P 1380502202273 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 133, value 2. -/
theorem cell17_meet : iter 133 153389133586 = iter 133 1380502202273 := by
  decide +kernel
/-- Cell 18 at j = 1015: u = 93347 + 1015*524288 = 532245667, B = 306573504274, arrivals 200/219. -/
theorem cell18_arrivals :
    iter 200 306573504274 = 1 ∧ iter 219 2759161538465 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306573504274 ↔ P 2759161538465 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 306573504274 ≠ iter k 2759161538465 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1015: u = 409824419 + 1015*452984832 = 460189428899, B = 265069111045906, arrivals 178/240. -/
theorem cell28_arrivals :
    iter 178 265069111045906 = 1 ∧ iter 240 2385621999413153 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265069111045906 ↔ P 2385621999413153 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 265069111045906 = iter 239 2385621999413153 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1015: [1, 2, 4, 6, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2339218 ≠ iter k 21052961 ∧
    iter k 4681234 ≠ iter k 42131105 ∧
    iter k 18719506 ≠ iter k 168475553 ∧
    iter k 74891026 ≠ iter k 674019233 ∧
    iter k 299577106 ≠ iter k 2696193953 ∧
    iter k 1197436690 ≠ iter k 10776930209 ∧
    iter k 306573504274 ≠ iter k 2759161538465 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1015
