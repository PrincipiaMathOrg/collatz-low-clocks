set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2473.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2473, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2473 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2473.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2473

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










/-- Cell 0 at j = 2473: u = 0 + 2473*2 = 4946, B = 2848978, arrivals 69/158. -/
theorem cell0_arrivals :
    iter 69 2848978 = 1 ∧ iter 158 25640801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2848978 ↔ P 25640801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2848978 ≠ iter k 25640801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2473: u = 1 + 2473*4 = 9893, B = 5698450, arrivals 186/186. -/
theorem cell1_arrivals :
    iter 186 5698450 = 1 ∧ iter 186 51286049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5698450 ↔ P 51286049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 37, value 144569. -/
theorem cell1_meet : iter 37 5698450 = iter 37 51286049 := by
  decide +kernel
/-- Cell 2 at j = 2473: u = 7 + 2473*8 = 19791, B = 11399698, arrivals 57/187. -/
theorem cell2_arrivals :
    iter 57 11399698 = 1 ∧ iter 187 102597281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11399698 ↔ P 102597281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 186, value 2. -/
theorem cell2_meet : iter 186 11399698 = iter 186 102597281 := by
  decide +kernel
/-- Cell 3 at j = 2473: u = 11 + 2473*16 = 39579, B = 22797586, arrivals 161/161. -/
theorem cell3_arrivals :
    iter 161 22797586 = 1 ∧ iter 161 205178273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22797586 ↔ P 205178273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 65, value 10307. -/
theorem cell3_meet : iter 65 22797586 = iter 65 205178273 := by
  decide +kernel
/-- Cell 4 at j = 2473: u = 19 + 2473*32 = 79155, B = 45593362, arrivals 127/105. -/
theorem cell4_arrivals :
    iter 127 45593362 = 1 ∧ iter 105 410340257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45593362 ↔ P 410340257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 126, value 2. -/
theorem cell4_meet : iter 126 45593362 = iter 126 410340257 := by
  decide +kernel
/-- Cell 5 at j = 2473: u = 3 + 2473*64 = 158275, B = 91166482, arrivals 128/128. -/
theorem cell5_arrivals :
    iter 128 91166482 = 1 ∧ iter 128 820498337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91166482 ↔ P 820498337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 41631590. -/
theorem cell5_meet : iter 36 91166482 = iter 36 820498337 := by
  decide +kernel
/-- Cell 6 at j = 2473: u = 99 + 2473*128 = 316643, B = 182386450, arrivals 164/164. -/
theorem cell6_arrivals :
    iter 164 182386450 = 1 ∧ iter 164 1641478049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182386450 ↔ P 1641478049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 46218701. -/
theorem cell6_meet : iter 21 182386450 = iter 21 1641478049 := by
  decide +kernel
/-- Cell 7 at j = 2473: u = 35 + 2473*256 = 633123, B = 364678930, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 364678930 = 1 ∧ iter 165 3282110369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364678930 ↔ P 3282110369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 54763607. -/
theorem cell7_meet : iter 17 364678930 = iter 17 3282110369 := by
  decide +kernel
/-- Cell 8 at j = 2473: u = 419 + 2473*512 = 1266595, B = 729558802, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 729558802 = 1 ∧ iter 131 6566029217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 729558802 ↔ P 6566029217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 41084021. -/
theorem cell8_meet : iter 20 729558802 = iter 20 6566029217 := by
  decide +kernel
/-- Cell 9 at j = 2473: u = 675 + 2473*1024 = 2533027, B = 1459023634, arrivals 167/167. -/
theorem cell9_arrivals :
    iter 167 1459023634 = 1 ∧ iter 167 13131212705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1459023634 ↔ P 13131212705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 41081375. -/
theorem cell9_meet : iter 21 1459023634 = iter 21 13131212705 := by
  decide +kernel
/-- Cell 10 at j = 2473: u = 163 + 2473*2048 = 5064867, B = 2917363474, arrivals 103/130. -/
theorem cell10_arrivals :
    iter 103 2917363474 = 1 ∧ iter 130 26256271265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2917363474 ↔ P 26256271265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2917363474 ≠ iter k 26256271265 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2473: u = 1187 + 2473*4096 = 10130595, B = 5835222802, arrivals 188/188. -/
theorem cell11_arrivals :
    iter 188 5835222802 = 1 ∧ iter 188 52517005217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5835222802 ↔ P 52517005217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 69314465. -/
theorem cell11_meet : iter 27 5835222802 = iter 27 52517005217 := by
  decide +kernel
/-- Cell 12 at j = 2473: u = 7331 + 2473*8192 = 20266147, B = 11673300754, arrivals 189/135. -/
theorem cell12_arrivals :
    iter 189 11673300754 = 1 ∧ iter 135 105059706785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11673300754 ↔ P 105059706785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11673300754 = iter 188 105059706785 := by
  decide +kernel
/-- Cell 13 at j = 2473: u = 3235 + 2473*16384 = 40520867, B = 23340019474, arrivals 198/209. -/
theorem cell13_arrivals :
    iter 198 23340019474 = 1 ∧ iter 209 210060175265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23340019474 ↔ P 210060175265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23340019474 ≠ iter k 210060175265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2473: u = 11427 + 2473*32768 = 81046691, B = 46682894098, arrivals 199/153. -/
theorem cell14_arrivals :
    iter 199 46682894098 = 1 ∧ iter 153 420146046881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46682894098 ↔ P 420146046881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 198, value 2. -/
theorem cell14_meet : iter 198 46682894098 = iter 198 420146046881 := by
  decide +kernel
/-- Cell 16 at j = 2473: u = 27811 + 2473*131072 = 324168867, B = 186721267474, arrivals 266/120. -/
theorem cell16_arrivals :
    iter 266 186721267474 = 1 ∧ iter 120 1680491407265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186721267474 ↔ P 1680491407265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 265, value 2. -/
theorem cell16_meet : iter 265 186721267474 = iter 265 1680491407265 := by
  decide +kernel
/-- Cell 17 at j = 2473: u = 224419 + 2473*262144 = 648506531, B = 373539761938, arrivals 202/259. -/
theorem cell17_arrivals :
    iter 202 373539761938 = 1 ∧ iter 259 3361857857441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373539761938 ↔ P 3361857857441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 373539761938 ≠ iter k 3361857857441 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2473: u = 93347 + 2473*524288 = 1296657571, B = 746874760978, arrivals 138/138. -/
theorem cell18_arrivals :
    iter 138 746874760978 = 1 ∧ iter 138 6721872848801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746874760978 ↔ P 6721872848801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 58, value 533513828. -/
theorem cell18_meet : iter 58 746874760978 = iter 58 6721872848801 := by
  decide +kernel
/-- Cell 28 at j = 2473: u = 409824419 + 2473*452984832 = 1120641313955, B = 645489396838162, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 645489396838162 = 1 ∧ iter 265 5809404571543457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 645489396838162 ↔ P 5809404571543457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 202171227824. -/
theorem cell28_meet : iter 37 645489396838162 = iter 37 5809404571543457 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2473: [0, 10, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2848978 ≠ iter k 25640801 ∧
    iter k 2917363474 ≠ iter k 26256271265 ∧
    iter k 23340019474 ≠ iter k 210060175265 ∧
    iter k 373539761938 ≠ iter k 3361857857441 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2473
