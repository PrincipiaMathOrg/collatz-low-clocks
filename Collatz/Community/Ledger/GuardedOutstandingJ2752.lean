set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2752.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2752, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2752 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2752.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2752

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










/-- Cell 0 at j = 2752: u = 0 + 2752*2 = 5504, B = 3170386, arrivals 85/109. -/
theorem cell0_arrivals :
    iter 85 3170386 = 1 ∧ iter 109 28533473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3170386 ↔ P 28533473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 3170386 = iter 108 28533473 := by
  decide +kernel
/-- Cell 1 at j = 2752: u = 1 + 2752*4 = 11009, B = 6341266, arrivals 102/118. -/
theorem cell1_arrivals :
    iter 102 6341266 = 1 ∧ iter 118 57071393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6341266 ↔ P 57071393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 117, value 2. -/
theorem cell1_meet : iter 117 6341266 = iter 117 57071393 := by
  decide +kernel
/-- Cell 2 at j = 2752: u = 7 + 2752*8 = 22023, B = 12685330, arrivals 111/119. -/
theorem cell2_arrivals :
    iter 111 12685330 = 1 ∧ iter 119 114167969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12685330 ↔ P 114167969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 118, value 2. -/
theorem cell2_meet : iter 118 12685330 = iter 118 114167969 := by
  decide +kernel
/-- Cell 3 at j = 2752: u = 11 + 2752*16 = 44043, B = 25368850, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 25368850 = 1 ∧ iter 88 228319649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25368850 ↔ P 228319649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 9153425. -/
theorem cell3_meet : iter 30 25368850 = iter 30 228319649 := by
  decide +kernel
/-- Cell 4 at j = 2752: u = 19 + 2752*32 = 88083, B = 50735890, arrivals 75/121. -/
theorem cell4_arrivals :
    iter 75 50735890 = 1 ∧ iter 121 456623009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50735890 ↔ P 456623009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 120, value 2. -/
theorem cell4_meet : iter 120 50735890 = iter 120 456623009 := by
  decide +kernel
/-- Cell 5 at j = 2752: u = 3 + 2752*64 = 176131, B = 101451538, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 101451538 = 1 ∧ iter 90 913063841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101451538 ↔ P 913063841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 11426186. -/
theorem cell5_meet : iter 19 101451538 = iter 19 913063841 := by
  decide +kernel
/-- Cell 6 at j = 2752: u = 99 + 2752*128 = 352355, B = 202956562, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 202956562 = 1 ∧ iter 161 1826609057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202956562 ↔ P 1826609057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 41, value 2896283. -/
theorem cell6_meet : iter 41 202956562 = iter 41 1826609057 := by
  decide +kernel
/-- Cell 7 at j = 2752: u = 35 + 2752*256 = 704547, B = 405819154, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 405819154 = 1 ∧ iter 108 3652372385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405819154 ↔ P 3652372385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40627739. -/
theorem cell7_meet : iter 16 405819154 = iter 16 3652372385 := by
  decide +kernel
/-- Cell 8 at j = 2752: u = 419 + 2752*512 = 1409443, B = 811839250, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 811839250 = 1 ∧ iter 125 7306553249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811839250 ↔ P 7306553249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 60956696. -/
theorem cell8_meet : iter 18 811839250 = iter 18 7306553249 := by
  decide +kernel
/-- Cell 9 at j = 2752: u = 675 + 2752*1024 = 2818723, B = 1623584530, arrivals 126/110. -/
theorem cell9_arrivals :
    iter 126 1623584530 = 1 ∧ iter 110 14612260769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1623584530 ↔ P 14612260769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 125, value 2. -/
theorem cell9_meet : iter 125 1623584530 = iter 125 14612260769 := by
  decide +kernel
/-- Cell 10 at j = 2752: u = 163 + 2752*2048 = 5636259, B = 3246485266, arrivals 95/222. -/
theorem cell10_arrivals :
    iter 95 3246485266 = 1 ∧ iter 222 29218367393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3246485266 ↔ P 29218367393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3246485266 ≠ iter k 29218367393 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2752: u = 1187 + 2752*4096 = 11273379, B = 6493466386, arrivals 112/193. -/
theorem cell11_arrivals :
    iter 112 6493466386 = 1 ∧ iter 193 58441197473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6493466386 ↔ P 58441197473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6493466386 ≠ iter k 58441197473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2752: u = 7331 + 2752*8192 = 22551715, B = 12989787922, arrivals 129/121. -/
theorem cell12_arrivals :
    iter 129 12989787922 = 1 ∧ iter 121 116908091297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12989787922 ↔ P 116908091297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 12989787922 = iter 128 116908091297 := by
  decide +kernel
/-- Cell 13 at j = 2752: u = 3235 + 2752*16384 = 45092003, B = 25972993810, arrivals 168/168. -/
theorem cell13_arrivals :
    iter 168 25972993810 = 1 ∧ iter 168 233756944289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25972993810 ↔ P 233756944289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 82365869. -/
theorem cell13_meet : iter 40 25972993810 = iter 40 233756944289 := by
  decide +kernel
/-- Cell 14 at j = 2752: u = 11427 + 2752*32768 = 90188963, B = 51948842770, arrivals 123/215. -/
theorem cell14_arrivals :
    iter 123 51948842770 = 1 ∧ iter 215 467539584929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51948842770 ↔ P 467539584929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 2. -/
theorem cell14_meet : iter 214 51948842770 = iter 214 467539584929 := by
  decide +kernel
/-- Cell 16 at j = 2752: u = 27811 + 2752*131072 = 360737955, B = 207785062162, arrivals 117/171. -/
theorem cell16_arrivals :
    iter 117 207785062162 = 1 ∧ iter 171 1870065559457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207785062162 ↔ P 1870065559457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 207785062162 = iter 170 1870065559457 := by
  decide +kernel
/-- Cell 17 at j = 2752: u = 224419 + 2752*262144 = 721644707, B = 415667351314, arrivals 294/172. -/
theorem cell17_arrivals :
    iter 294 415667351314 = 1 ∧ iter 172 3741006161825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 415667351314 ↔ P 3741006161825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 293, value 2. -/
theorem cell17_meet : iter 293 415667351314 = iter 293 3741006161825 := by
  decide +kernel
/-- Cell 18 at j = 2752: u = 93347 + 2752*524288 = 1442933923, B = 831129939730, arrivals 127/257. -/
theorem cell18_arrivals :
    iter 127 831129939730 = 1 ∧ iter 257 7480169457569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831129939730 ↔ P 7480169457569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 256, value 2. -/
theorem cell18_meet : iter 256 831129939730 = iter 256 7480169457569 := by
  decide +kernel
/-- Cell 28 at j = 2752: u = 409824419 + 2752*452984832 = 1247024082083, B = 718285871279890, arrivals 178/262. -/
theorem cell28_arrivals :
    iter 178 718285871279890 = 1 ∧ iter 262 6464572841519009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 718285871279890 ↔ P 6464572841519009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 261, value 2. -/
theorem cell28_meet : iter 261 718285871279890 = iter 261 6464572841519009 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2752: [10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3246485266 ≠ iter k 29218367393 ∧
    iter k 6493466386 ≠ iter k 58441197473 :=
  ⟨cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ2752
