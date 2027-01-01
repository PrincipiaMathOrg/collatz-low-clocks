set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2012.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2012, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2012 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2012.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2012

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










/-- Cell 0 at j = 2012: u = 0 + 2012*2 = 4024, B = 2317906, arrivals 69/72. -/
theorem cell0_arrivals :
    iter 69 2317906 = 1 ∧ iter 72 20861153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2317906 ↔ P 20861153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2317906 ≠ iter k 20861153 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2012: u = 1 + 2012*4 = 8049, B = 4636306, arrivals 73/135. -/
theorem cell1_arrivals :
    iter 73 4636306 = 1 ∧ iter 135 41726753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4636306 ↔ P 41726753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 134, value 2. -/
theorem cell1_meet : iter 134 4636306 = iter 134 41726753 := by
  decide +kernel
/-- Cell 2 at j = 2012: u = 7 + 2012*8 = 16103, B = 9275410, arrivals 71/109. -/
theorem cell2_arrivals :
    iter 71 9275410 = 1 ∧ iter 109 83478689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9275410 ↔ P 83478689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 108, value 2. -/
theorem cell2_meet : iter 108 9275410 = iter 108 83478689 := by
  decide +kernel
/-- Cell 3 at j = 2012: u = 11 + 2012*16 = 32203, B = 18549010, arrivals 72/251. -/
theorem cell3_arrivals :
    iter 72 18549010 = 1 ∧ iter 251 166941089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18549010 ↔ P 166941089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18549010 ≠ iter k 166941089 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2012: u = 19 + 2012*32 = 64403, B = 37096210, arrivals 95/111. -/
theorem cell4_arrivals :
    iter 95 37096210 = 1 ∧ iter 111 333865889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37096210 ↔ P 333865889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 2. -/
theorem cell4_meet : iter 110 37096210 = iter 110 333865889 := by
  decide +kernel
/-- Cell 5 at j = 2012: u = 3 + 2012*64 = 128771, B = 74172178, arrivals 139/112. -/
theorem cell5_arrivals :
    iter 139 74172178 = 1 ∧ iter 112 667549601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74172178 ↔ P 667549601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74172178 ≠ iter k 667549601 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2012: u = 99 + 2012*128 = 257635, B = 148397842, arrivals 75/151. -/
theorem cell6_arrivals :
    iter 75 148397842 = 1 ∧ iter 151 1335580577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148397842 ↔ P 1335580577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 148397842 = iter 150 1335580577 := by
  decide +kernel
/-- Cell 7 at j = 2012: u = 35 + 2012*256 = 515107, B = 296701714, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 296701714 = 1 ∧ iter 141 2670315425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296701714 ↔ P 2670315425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 29703674. -/
theorem cell7_meet : iter 16 296701714 = iter 16 2670315425 := by
  decide +kernel
/-- Cell 8 at j = 2012: u = 419 + 2012*512 = 1030563, B = 593604370, arrivals 115/153. -/
theorem cell8_arrivals :
    iter 115 593604370 = 1 ∧ iter 153 5342439329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593604370 ↔ P 5342439329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 152, value 2. -/
theorem cell8_meet : iter 152 593604370 = iter 152 5342439329 := by
  decide +kernel
/-- Cell 9 at j = 2012: u = 675 + 2012*1024 = 2060963, B = 1187114770, arrivals 127/127. -/
theorem cell9_arrivals :
    iter 127 1187114770 = 1 ∧ iter 127 10684032929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1187114770 ↔ P 10684032929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 28202600. -/
theorem cell9_meet : iter 26 1187114770 = iter 26 10684032929 := by
  decide +kernel
/-- Cell 10 at j = 2012: u = 163 + 2012*2048 = 4120739, B = 2373545746, arrivals 136/212. -/
theorem cell10_arrivals :
    iter 136 2373545746 = 1 ∧ iter 212 21361911713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2373545746 ↔ P 21361911713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 2373545746 = iter 211 21361911713 := by
  decide +kernel
/-- Cell 11 at j = 2012: u = 1187 + 2012*4096 = 8242339, B = 4747587346, arrivals 175/164. -/
theorem cell11_arrivals :
    iter 175 4747587346 = 1 ∧ iter 164 42728286113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4747587346 ↔ P 42728286113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4747587346 ≠ iter k 42728286113 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2012: u = 7331 + 2012*8192 = 16489635, B = 9498029842, arrivals 81/222. -/
theorem cell12_arrivals :
    iter 81 9498029842 = 1 ∧ iter 222 85482268577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9498029842 ↔ P 85482268577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9498029842 ≠ iter k 85482268577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2012: u = 3235 + 2012*16384 = 32967843, B = 18989477650, arrivals 166/150. -/
theorem cell13_arrivals :
    iter 166 18989477650 = 1 ∧ iter 150 170905298849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18989477650 ↔ P 170905298849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 18989477650 = iter 165 170905298849 := by
  decide +kernel
/-- Cell 14 at j = 2012: u = 11427 + 2012*32768 = 65940643, B = 37981810450, arrivals 216/216. -/
theorem cell14_arrivals :
    iter 216 37981810450 = 1 ∧ iter 216 341836294049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37981810450 ↔ P 341836294049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 60224186. -/
theorem cell14_meet : iter 41 37981810450 = iter 41 341836294049 := by
  decide +kernel
/-- Cell 16 at j = 2012: u = 27811 + 2012*131072 = 263744675, B = 151916932882, arrivals 226/169. -/
theorem cell16_arrivals :
    iter 226 151916932882 = 1 ∧ iter 169 1367252395937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151916932882 ↔ P 1367252395937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 151916932882 ≠ iter k 1367252395937 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2012: u = 224419 + 2012*262144 = 527658147, B = 303931092754, arrivals 124/292. -/
theorem cell17_arrivals :
    iter 124 303931092754 = 1 ∧ iter 292 2735379834785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303931092754 ↔ P 2735379834785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 291, value 2. -/
theorem cell17_meet : iter 291 303931092754 = iter 291 2735379834785 := by
  decide +kernel
/-- Cell 18 at j = 2012: u = 93347 + 2012*524288 = 1054960803, B = 607657422610, arrivals 220/220. -/
theorem cell18_arrivals :
    iter 220 607657422610 = 1 ∧ iter 220 5468916803489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 607657422610 ↔ P 5468916803489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 82, value 41248973. -/
theorem cell18_meet : iter 82 607657422610 = iter 82 5468916803489 := by
  decide +kernel
/-- Cell 28 at j = 2012: u = 409824419 + 2012*452984832 = 911815306403, B = 525205616488210, arrivals 176/214. -/
theorem cell28_arrivals :
    iter 176 525205616488210 = 1 ∧ iter 214 4726850548393889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525205616488210 ↔ P 4726850548393889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 213, value 2. -/
theorem cell28_meet : iter 213 525205616488210 = iter 213 4726850548393889 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2012: [0, 3, 5, 11, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2317906 ≠ iter k 20861153 ∧
    iter k 18549010 ≠ iter k 166941089 ∧
    iter k 74172178 ≠ iter k 667549601 ∧
    iter k 4747587346 ≠ iter k 42728286113 ∧
    iter k 9498029842 ≠ iter k 85482268577 ∧
    iter k 151916932882 ≠ iter k 1367252395937 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2012
