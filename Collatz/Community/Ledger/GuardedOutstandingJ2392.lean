set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2392.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2392, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2392 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2392.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2392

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










/-- Cell 0 at j = 2392: u = 0 + 2392*2 = 4784, B = 2755666, arrivals 66/150. -/
theorem cell0_arrivals :
    iter 66 2755666 = 1 ∧ iter 150 24800993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2755666 ↔ P 24800993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2755666 = iter 149 24800993 := by
  decide +kernel
/-- Cell 1 at j = 2392: u = 1 + 2392*4 = 9569, B = 5511826, arrivals 113/132. -/
theorem cell1_arrivals :
    iter 113 5511826 = 1 ∧ iter 132 49606433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5511826 ↔ P 49606433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5511826 ≠ iter k 49606433 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2392: u = 7 + 2392*8 = 19143, B = 11026450, arrivals 76/68. -/
theorem cell2_arrivals :
    iter 76 11026450 = 1 ∧ iter 68 99238049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11026450 ↔ P 99238049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 2. -/
theorem cell2_meet : iter 75 11026450 = iter 75 99238049 := by
  decide +kernel
/-- Cell 3 at j = 2392: u = 11 + 2392*16 = 38283, B = 22051090, arrivals 142/115. -/
theorem cell3_arrivals :
    iter 142 22051090 = 1 ∧ iter 115 198459809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22051090 ↔ P 198459809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22051090 ≠ iter k 198459809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2392: u = 19 + 2392*32 = 76563, B = 44100370, arrivals 143/81. -/
theorem cell4_arrivals :
    iter 143 44100370 = 1 ∧ iter 81 396903329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44100370 ↔ P 396903329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 44100370 = iter 142 396903329 := by
  decide +kernel
/-- Cell 5 at j = 2392: u = 3 + 2392*64 = 153091, B = 88180498, arrivals 136/155. -/
theorem cell5_arrivals :
    iter 136 88180498 = 1 ∧ iter 155 793624481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88180498 ↔ P 793624481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 88180498 ≠ iter k 793624481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2392: u = 99 + 2392*128 = 306275, B = 176414482, arrivals 80/118. -/
theorem cell6_arrivals :
    iter 80 176414482 = 1 ∧ iter 118 1587730337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176414482 ↔ P 1587730337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 176414482 = iter 117 1587730337 := by
  decide +kernel
/-- Cell 7 at j = 2392: u = 35 + 2392*256 = 612387, B = 352734994, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 352734994 = 1 ∧ iter 119 3174614945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352734994 ↔ P 3174614945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 35313329. -/
theorem cell7_meet : iter 16 352734994 = iter 16 3174614945 := by
  decide +kernel
/-- Cell 8 at j = 2392: u = 419 + 2392*512 = 1225123, B = 705670930, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 705670930 = 1 ∧ iter 120 6351038369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705670930 ↔ P 6351038369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 52985081. -/
theorem cell8_meet : iter 18 705670930 = iter 18 6351038369 := by
  decide +kernel
/-- Cell 9 at j = 2392: u = 675 + 2392*1024 = 2450083, B = 1411247890, arrivals 121/86. -/
theorem cell9_arrivals :
    iter 121 1411247890 = 1 ∧ iter 86 12701231009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1411247890 ↔ P 12701231009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1411247890 ≠ iter k 12701231009 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2392: u = 163 + 2392*2048 = 4898979, B = 2821811986, arrivals 122/263. -/
theorem cell10_arrivals :
    iter 122 2821811986 = 1 ∧ iter 263 25396307873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2821811986 ↔ P 25396307873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2821811986 ≠ iter k 25396307873 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2392: u = 1187 + 2392*4096 = 9798819, B = 5644119826, arrivals 199/199. -/
theorem cell11_arrivals :
    iter 199 5644119826 = 1 ∧ iter 199 50797078433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5644119826 ↔ P 50797078433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 1913510. -/
theorem cell11_meet : iter 67 5644119826 = iter 67 50797078433 := by
  decide +kernel
/-- Cell 12 at j = 2392: u = 7331 + 2392*8192 = 19602595, B = 11291094802, arrivals 227/124. -/
theorem cell12_arrivals :
    iter 227 11291094802 = 1 ∧ iter 124 101619853217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11291094802 ↔ P 101619853217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11291094802 ≠ iter k 101619853217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2392: u = 3235 + 2392*16384 = 39193763, B = 22575607570, arrivals 182/182. -/
theorem cell13_arrivals :
    iter 182 22575607570 = 1 ∧ iter 182 203180468129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22575607570 ↔ P 203180468129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 90608672. -/
theorem cell13_meet : iter 46 22575607570 = iter 46 203180468129 := by
  decide +kernel
/-- Cell 14 at j = 2392: u = 11427 + 2392*32768 = 78392483, B = 45154070290, arrivals 145/145. -/
theorem cell14_arrivals :
    iter 145 45154070290 = 1 ∧ iter 145 406386632609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45154070290 ↔ P 406386632609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 20. -/
theorem cell14_meet : iter 139 45154070290 = iter 139 406386632609 := by
  decide +kernel
/-- Cell 16 at j = 2392: u = 27811 + 2392*131072 = 313552035, B = 180605972242, arrivals 296/269. -/
theorem cell16_arrivals :
    iter 296 180605972242 = 1 ∧ iter 269 1625453750177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180605972242 ↔ P 1625453750177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180605972242 ≠ iter k 1625453750177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2392: u = 224419 + 2392*262144 = 627272867, B = 361309171474, arrivals 186/194. -/
theorem cell17_arrivals :
    iter 186 361309171474 = 1 ∧ iter 194 3251782543265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361309171474 ↔ P 3251782543265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 193, value 2. -/
theorem cell17_meet : iter 193 361309171474 = iter 193 3251782543265 := by
  decide +kernel
/-- Cell 18 at j = 2392: u = 93347 + 2392*524288 = 1254190243, B = 722413580050, arrivals 92/157. -/
theorem cell18_arrivals :
    iter 92 722413580050 = 1 ∧ iter 157 6501722220449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722413580050 ↔ P 6501722220449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 722413580050 ≠ iter k 6501722220449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2392: u = 409824419 + 2392*452984832 = 1083949542563, B = 624354936516370, arrivals 238/238. -/
theorem cell28_arrivals :
    iter 238 624354936516370 = 1 ∧ iter 238 5619194428647329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624354936516370 ↔ P 5619194428647329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 146663839172. -/
theorem cell28_meet : iter 39 624354936516370 = iter 39 5619194428647329 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2392: [1, 3, 5, 9, 10, 12, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5511826 ≠ iter k 49606433 ∧
    iter k 22051090 ≠ iter k 198459809 ∧
    iter k 88180498 ≠ iter k 793624481 ∧
    iter k 1411247890 ≠ iter k 12701231009 ∧
    iter k 2821811986 ≠ iter k 25396307873 ∧
    iter k 11291094802 ≠ iter k 101619853217 ∧
    iter k 180605972242 ≠ iter k 1625453750177 ∧
    iter k 722413580050 ≠ iter k 6501722220449 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2392
