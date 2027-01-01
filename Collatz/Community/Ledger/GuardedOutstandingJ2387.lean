set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2387.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2387, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2387 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2387.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2387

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










/-- Cell 0 at j = 2387: u = 0 + 2387*2 = 4774, B = 2749906, arrivals 123/150. -/
theorem cell0_arrivals :
    iter 123 2749906 = 1 ∧ iter 150 24749153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2749906 ↔ P 24749153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2749906 ≠ iter k 24749153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2387: u = 1 + 2387*4 = 9549, B = 5500306, arrivals 113/151. -/
theorem cell1_arrivals :
    iter 113 5500306 = 1 ∧ iter 151 49502753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5500306 ↔ P 49502753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 150, value 2. -/
theorem cell1_meet : iter 150 5500306 = iter 150 49502753 := by
  decide +kernel
/-- Cell 2 at j = 2387: u = 7 + 2387*8 = 19103, B = 11003410, arrivals 95/133. -/
theorem cell2_arrivals :
    iter 95 11003410 = 1 ∧ iter 133 99030689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11003410 ↔ P 99030689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 11003410 = iter 132 99030689 := by
  decide +kernel
/-- Cell 3 at j = 2387: u = 11 + 2387*16 = 38203, B = 22005010, arrivals 115/134. -/
theorem cell3_arrivals :
    iter 115 22005010 = 1 ∧ iter 134 198045089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22005010 ↔ P 198045089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22005010 ≠ iter k 198045089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2387: u = 19 + 2387*32 = 76403, B = 44008210, arrivals 154/143. -/
theorem cell4_arrivals :
    iter 154 44008210 = 1 ∧ iter 143 396073889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44008210 ↔ P 396073889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44008210 ≠ iter k 396073889 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2387: u = 3 + 2387*64 = 152771, B = 87996178, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 87996178 = 1 ∧ iter 144 791965601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87996178 ↔ P 791965601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 66, value 4832966. -/
theorem cell5_meet : iter 66 87996178 = iter 66 791965601 := by
  decide +kernel
/-- Cell 6 at j = 2387: u = 99 + 2387*128 = 305635, B = 176045842, arrivals 145/80. -/
theorem cell6_arrivals :
    iter 145 176045842 = 1 ∧ iter 80 1584412577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176045842 ↔ P 1584412577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 176045842 ≠ iter k 1584412577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2387: u = 35 + 2387*256 = 611107, B = 351997714, arrivals 241/241. -/
theorem cell7_arrivals :
    iter 241 351997714 = 1 ∧ iter 241 3167979425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351997714 ↔ P 3167979425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 118933373. -/
theorem cell7_meet : iter 19 351997714 = iter 19 3167979425 := by
  decide +kernel
/-- Cell 8 at j = 2387: u = 419 + 2387*512 = 1222563, B = 704196370, arrivals 158/120. -/
theorem cell8_arrivals :
    iter 158 704196370 = 1 ∧ iter 120 6337767329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704196370 ↔ P 6337767329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 157, value 2. -/
theorem cell8_meet : iter 157 704196370 = iter 157 6337767329 := by
  decide +kernel
/-- Cell 9 at j = 2387: u = 675 + 2387*1024 = 2444963, B = 1408298770, arrivals 83/170. -/
theorem cell9_arrivals :
    iter 83 1408298770 = 1 ∧ iter 170 12674688929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1408298770 ↔ P 12674688929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1408298770 ≠ iter k 12674688929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2387: u = 163 + 2387*2048 = 4888739, B = 2815913746, arrivals 152/152. -/
theorem cell10_arrivals :
    iter 152 2815913746 = 1 ∧ iter 152 25343223713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2815913746 ↔ P 25343223713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 50, value 706367. -/
theorem cell10_meet : iter 50 2815913746 = iter 50 25343223713 := by
  decide +kernel
/-- Cell 11 at j = 2387: u = 1187 + 2387*4096 = 9778339, B = 5632323346, arrivals 161/207. -/
theorem cell11_arrivals :
    iter 161 5632323346 = 1 ∧ iter 207 50690910113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5632323346 ↔ P 50690910113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5632323346 = iter 206 50690910113 := by
  decide +kernel
/-- Cell 12 at j = 2387: u = 7331 + 2387*8192 = 19561635, B = 11267501842, arrivals 208/124. -/
theorem cell12_arrivals :
    iter 208 11267501842 = 1 ∧ iter 124 101407516577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11267501842 ↔ P 101407516577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11267501842 = iter 207 101407516577 := by
  decide +kernel
/-- Cell 13 at j = 2387: u = 3235 + 2387*16384 = 39111843, B = 22528421650, arrivals 174/209. -/
theorem cell13_arrivals :
    iter 174 22528421650 = 1 ∧ iter 209 202755794849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22528421650 ↔ P 202755794849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22528421650 ≠ iter k 202755794849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2387: u = 11427 + 2387*32768 = 78228643, B = 45059698450, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 45059698450 = 1 ∧ iter 210 405537286049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45059698450 ↔ P 405537286049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 152, value 3503. -/
theorem cell14_meet : iter 152 45059698450 = iter 152 405537286049 := by
  decide +kernel
/-- Cell 16 at j = 2387: u = 27811 + 2387*131072 = 312896675, B = 180228484882, arrivals 155/155. -/
theorem cell16_arrivals :
    iter 155 180228484882 = 1 ∧ iter 155 1622056363937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180228484882 ↔ P 1622056363937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 802825445. -/
theorem cell16_meet : iter 30 180228484882 = iter 30 1622056363937 := by
  decide +kernel
/-- Cell 17 at j = 2387: u = 224419 + 2387*262144 = 625962147, B = 360554196754, arrivals 167/232. -/
theorem cell17_arrivals :
    iter 167 360554196754 = 1 ∧ iter 232 3244987770785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 360554196754 ↔ P 3244987770785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 360554196754 ≠ iter k 3244987770785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2387: u = 93347 + 2387*524288 = 1251568803, B = 720903630610, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 720903630610 = 1 ∧ iter 187 6488132675489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 720903630610 ↔ P 6488132675489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 95, value 1451621. -/
theorem cell18_meet : iter 95 720903630610 = iter 95 6488132675489 := by
  decide +kernel
/-- Cell 28 at j = 2387: u = 409824419 + 2387*452984832 = 1081684618403, B = 623050340200210, arrivals 181/238. -/
theorem cell28_arrivals :
    iter 181 623050340200210 = 1 ∧ iter 238 5607453061801889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623050340200210 ↔ P 5607453061801889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 623050340200210 ≠ iter k 5607453061801889 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2387: [0, 3, 4, 6, 9, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2749906 ≠ iter k 24749153 ∧
    iter k 22005010 ≠ iter k 198045089 ∧
    iter k 44008210 ≠ iter k 396073889 ∧
    iter k 176045842 ≠ iter k 1584412577 ∧
    iter k 1408298770 ≠ iter k 12674688929 ∧
    iter k 22528421650 ≠ iter k 202755794849 ∧
    iter k 360554196754 ≠ iter k 3244987770785 ∧
    iter k 623050340200210 ≠ iter k 5607453061801889 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2387
