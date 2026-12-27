set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 318.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 318, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 318 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 318.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ318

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










/-- Cell 0 at j = 318: u = 0 + 318*2 = 636, B = 366418, arrivals 117/136. -/
theorem cell0_arrivals :
    iter 117 366418 = 1 ∧ iter 136 3297761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366418 ↔ P 3297761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 366418 ≠ iter k 3297761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 318: u = 1 + 318*4 = 1273, B = 733330, arrivals 137/61. -/
theorem cell1_arrivals :
    iter 137 733330 = 1 ∧ iter 61 6599969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733330 ↔ P 6599969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 2. -/
theorem cell1_meet : iter 136 733330 = iter 136 6599969 := by
  decide +kernel
/-- Cell 2 at j = 318: u = 7 + 318*8 = 2551, B = 1469458, arrivals 157/100. -/
theorem cell2_arrivals :
    iter 157 1469458 = 1 ∧ iter 100 13225121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1469458 ↔ P 13225121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1469458 ≠ iter k 13225121 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 318: u = 11 + 318*16 = 5099, B = 2937106, arrivals 120/128. -/
theorem cell3_arrivals :
    iter 120 2937106 = 1 ∧ iter 128 26433953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2937106 ↔ P 26433953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 2937106 = iter 127 26433953 := by
  decide +kernel
/-- Cell 4 at j = 318: u = 19 + 318*32 = 10195, B = 5872402, arrivals 64/102. -/
theorem cell4_arrivals :
    iter 64 5872402 = 1 ∧ iter 102 52851617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5872402 ↔ P 52851617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 101, value 2. -/
theorem cell4_meet : iter 101 5872402 = iter 101 52851617 := by
  decide +kernel
/-- Cell 5 at j = 318: u = 3 + 318*64 = 20355, B = 11724562, arrivals 103/84. -/
theorem cell5_arrivals :
    iter 103 11724562 = 1 ∧ iter 84 105521057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11724562 ↔ P 105521057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 11724562 ≠ iter k 105521057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 318: u = 99 + 318*128 = 40803, B = 23502610, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 23502610 = 1 ∧ iter 142 211523489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23502610 ↔ P 211523489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 56, value 830. -/
theorem cell6_meet : iter 56 23502610 = iter 56 211523489 := by
  decide +kernel
/-- Cell 7 at j = 318: u = 35 + 318*256 = 81443, B = 46911250, arrivals 151/124. -/
theorem cell7_arrivals :
    iter 151 46911250 = 1 ∧ iter 124 422201249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46911250 ↔ P 422201249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 46911250 ≠ iter k 422201249 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 318: u = 419 + 318*512 = 163235, B = 94023442, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 94023442 = 1 ∧ iter 190 846210977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94023442 ↔ P 846210977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 10589582. -/
theorem cell8_meet : iter 19 94023442 = iter 19 846210977 := by
  decide +kernel
/-- Cell 9 at j = 318: u = 675 + 318*1024 = 326307, B = 187952914, arrivals 69/118. -/
theorem cell9_arrivals :
    iter 69 187952914 = 1 ∧ iter 118 1691576225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187952914 ↔ P 1691576225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 187952914 ≠ iter k 1691576225 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 318: u = 163 + 318*2048 = 651427, B = 375222034, arrivals 146/108. -/
theorem cell10_arrivals :
    iter 146 375222034 = 1 ∧ iter 108 3376998305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375222034 ↔ P 3376998305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 375222034 = iter 145 3376998305 := by
  decide +kernel
/-- Cell 11 at j = 318: u = 1187 + 318*4096 = 1303715, B = 750939922, arrivals 128/212. -/
theorem cell11_arrivals :
    iter 128 750939922 = 1 ∧ iter 212 6758459297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750939922 ↔ P 6758459297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 211, value 2. -/
theorem cell11_meet : iter 211 750939922 = iter 211 6758459297 := by
  decide +kernel
/-- Cell 12 at j = 318: u = 7331 + 318*8192 = 2612387, B = 1504734994, arrivals 110/194. -/
theorem cell12_arrivals :
    iter 110 1504734994 = 1 ∧ iter 194 13542614945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1504734994 ↔ P 13542614945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 1504734994 = iter 193 13542614945 := by
  decide +kernel
/-- Cell 13 at j = 318: u = 3235 + 318*16384 = 5213347, B = 3002887954, arrivals 168/157. -/
theorem cell13_arrivals :
    iter 168 3002887954 = 1 ∧ iter 157 27025991585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3002887954 ↔ P 27025991585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3002887954 ≠ iter k 27025991585 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 318: u = 11427 + 318*32768 = 10431651, B = 6008631058, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 6008631058 = 1 ∧ iter 139 54077679521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6008631058 ↔ P 54077679521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 35810. -/
theorem cell14_meet : iter 76 6008631058 = iter 76 54077679521 := by
  decide +kernel
/-- Cell 16 at j = 318: u = 27811 + 318*131072 = 41708707, B = 24024215314, arrivals 141/179. -/
theorem cell16_arrivals :
    iter 141 24024215314 = 1 ∧ iter 179 216217937825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24024215314 ↔ P 216217937825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 178, value 2. -/
theorem cell16_meet : iter 178 24024215314 = iter 178 216217937825 := by
  decide +kernel
/-- Cell 17 at j = 318: u = 224419 + 318*262144 = 83586211, B = 48145657618, arrivals 115/145. -/
theorem cell17_arrivals :
    iter 115 48145657618 = 1 ∧ iter 145 433310918561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48145657618 ↔ P 433310918561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 48145657618 = iter 144 433310918561 := by
  decide +kernel
/-- Cell 18 at j = 318: u = 93347 + 318*524288 = 166816931, B = 96086552338, arrivals 143/146. -/
theorem cell18_arrivals :
    iter 143 96086552338 = 1 ∧ iter 146 864778971041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96086552338 ↔ P 864778971041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 96086552338 ≠ iter k 864778971041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 318: u = 409824419 + 318*452984832 = 144459000995, B = 83208384573202, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 83208384573202 = 1 ∧ iter 197 748875461158817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83208384573202 ↔ P 748875461158817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 69, value 261202628. -/
theorem cell28_meet : iter 69 83208384573202 = iter 69 748875461158817 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 318: [0, 2, 5, 7, 9, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 366418 ≠ iter k 3297761 ∧
    iter k 1469458 ≠ iter k 13225121 ∧
    iter k 11724562 ≠ iter k 105521057 ∧
    iter k 46911250 ≠ iter k 422201249 ∧
    iter k 187952914 ≠ iter k 1691576225 ∧
    iter k 3002887954 ≠ iter k 27025991585 ∧
    iter k 96086552338 ≠ iter k 864778971041 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ318
