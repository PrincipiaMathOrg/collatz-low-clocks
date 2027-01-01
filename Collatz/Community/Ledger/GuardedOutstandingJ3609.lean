set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3609.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3609, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3609 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3609.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3609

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










/-- Cell 0 at j = 3609: u = 0 + 3609*2 = 7218, B = 4157650, arrivals 65/195. -/
theorem cell0_arrivals :
    iter 65 4157650 = 1 ∧ iter 195 37418849 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4157650 ↔ P 37418849 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4157650 = iter 194 37418849 := by
  decide +kernel
/-- Cell 1 at j = 3609: u = 1 + 3609*4 = 14437, B = 8315794, arrivals 93/66. -/
theorem cell1_arrivals :
    iter 93 8315794 = 1 ∧ iter 66 74842145 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8315794 ↔ P 74842145 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8315794 ≠ iter k 74842145 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3609: u = 7 + 3609*8 = 28879, B = 16634386, arrivals 124/94. -/
theorem cell2_arrivals :
    iter 124 16634386 = 1 ∧ iter 94 149709473 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16634386 ↔ P 149709473 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 16634386 = iter 123 149709473 := by
  decide +kernel
/-- Cell 3 at j = 3609: u = 11 + 3609*16 = 57755, B = 33266962, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 33266962 = 1 ∧ iter 109 299402657 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33266962 ↔ P 299402657 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 18004754. -/
theorem cell3_meet : iter 31 33266962 = iter 31 299402657 := by
  decide +kernel
/-- Cell 4 at j = 3609: u = 19 + 3609*32 = 115507, B = 66532114, arrivals 126/126. -/
theorem cell4_arrivals :
    iter 126 66532114 = 1 ∧ iter 126 598789025 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66532114 ↔ P 598789025 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 97, value 911. -/
theorem cell4_meet : iter 97 66532114 = iter 97 598789025 := by
  decide +kernel
/-- Cell 5 at j = 3609: u = 3 + 3609*64 = 230979, B = 133043986, arrivals 111/127. -/
theorem cell5_arrivals :
    iter 111 133043986 = 1 ∧ iter 127 1197395873 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133043986 ↔ P 1197395873 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 2. -/
theorem cell5_meet : iter 126 133043986 = iter 126 1197395873 := by
  decide +kernel
/-- Cell 6 at j = 3609: u = 99 + 3609*128 = 462051, B = 266141458, arrivals 112/112. -/
theorem cell6_arrivals :
    iter 112 266141458 = 1 ∧ iter 112 2395273121 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 266141458 ↔ P 2395273121 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 534089. -/
theorem cell6_meet : iter 47 266141458 = iter 47 2395273121 := by
  decide +kernel
/-- Cell 7 at j = 3609: u = 35 + 3609*256 = 923939, B = 532188946, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 532188946 = 1 ∧ iter 129 4789700513 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532188946 ↔ P 4789700513 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 79918481. -/
theorem cell7_meet : iter 17 532188946 = iter 17 4789700513 := by
  decide +kernel
/-- Cell 8 at j = 3609: u = 419 + 3609*512 = 1848227, B = 1064578834, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1064578834 = 1 ∧ iter 130 9581209505 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1064578834 ↔ P 9581209505 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 46, value 52751. -/
theorem cell8_meet : iter 46 1064578834 = iter 46 9581209505 := by
  decide +kernel
/-- Cell 9 at j = 3609: u = 675 + 3609*1024 = 3696291, B = 2129063698, arrivals 131/131. -/
theorem cell9_arrivals :
    iter 131 2129063698 = 1 ∧ iter 131 19161573281 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2129063698 ↔ P 19161573281 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 8430122. -/
theorem cell9_meet : iter 27 2129063698 = iter 27 19161573281 := by
  decide +kernel
/-- Cell 10 at j = 3609: u = 163 + 3609*2048 = 7391395, B = 4257443602, arrivals 116/151. -/
theorem cell10_arrivals :
    iter 116 4257443602 = 1 ∧ iter 151 38316992417 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4257443602 ↔ P 38316992417 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4257443602 ≠ iter k 38316992417 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3609: u = 1187 + 3609*4096 = 14783651, B = 8515383058, arrivals 133/76. -/
theorem cell11_arrivals :
    iter 133 8515383058 = 1 ∧ iter 76 76638447521 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8515383058 ↔ P 76638447521 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8515383058 ≠ iter k 76638447521 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3609: u = 7331 + 3609*8192 = 29572259, B = 17033621266, arrivals 245/123. -/
theorem cell12_arrivals :
    iter 245 17033621266 = 1 ∧ iter 123 153302591393 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17033621266 ↔ P 153302591393 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 244, value 2. -/
theorem cell12_meet : iter 244 17033621266 = iter 244 153302591393 := by
  decide +kernel
/-- Cell 13 at j = 3609: u = 3235 + 3609*16384 = 59133091, B = 34060660498, arrivals 124/119. -/
theorem cell13_arrivals :
    iter 124 34060660498 = 1 ∧ iter 119 306545944481 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34060660498 ↔ P 306545944481 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34060660498 ≠ iter k 306545944481 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3609: u = 11427 + 3609*32768 = 118271139, B = 68124176146, arrivals 171/209. -/
theorem cell14_arrivals :
    iter 171 68124176146 = 1 ∧ iter 209 613117585313 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68124176146 ↔ P 613117585313 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 68124176146 = iter 208 613117585313 := by
  decide +kernel
/-- Cell 16 at j = 3609: u = 27811 + 3609*131072 = 473066659, B = 272486395666, arrivals 122/211. -/
theorem cell16_arrivals :
    iter 122 272486395666 = 1 ∧ iter 211 2452377560993 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272486395666 ↔ P 2452377560993 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 272486395666 ≠ iter k 2452377560993 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3609: u = 224419 + 3609*262144 = 946302115, B = 545070018322, arrivals 128/185. -/
theorem cell17_arrivals :
    iter 128 545070018322 = 1 ∧ iter 185 4905630164897 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545070018322 ↔ P 4905630164897 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 545070018322 ≠ iter k 4905630164897 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3609: u = 93347 + 3609*524288 = 1892248739, B = 1089935273746, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1089935273746 = 1 ∧ iter 194 9809417463713 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1089935273746 ↔ P 9809417463713 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 72, value 34642262. -/
theorem cell18_meet : iter 72 1089935273746 = iter 72 9809417463713 := by
  decide +kernel
/-- Cell 28 at j = 3609: u = 409824419 + 3609*452984832 = 1635232083107, B = 941893679869714, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 941893679869714 = 1 ∧ iter 164 8477043118827425 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941893679869714 ↔ P 8477043118827425 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 196671241667. -/
theorem cell28_meet : iter 36 941893679869714 = iter 36 8477043118827425 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3609: [1, 10, 11, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8315794 ≠ iter k 74842145 ∧
    iter k 4257443602 ≠ iter k 38316992417 ∧
    iter k 8515383058 ≠ iter k 76638447521 ∧
    iter k 34060660498 ≠ iter k 306545944481 ∧
    iter k 272486395666 ≠ iter k 2452377560993 ∧
    iter k 545070018322 ≠ iter k 4905630164897 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3609
