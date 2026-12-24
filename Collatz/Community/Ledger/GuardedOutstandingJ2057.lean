set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2057.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2057, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2057 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2057.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2057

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










/-- Cell 0 at j = 2057: u = 0 + 2057*2 = 4114, B = 2369746, arrivals 99/172. -/
theorem cell0_arrivals :
    iter 99 2369746 = 1 ∧ iter 172 21327713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2369746 ↔ P 21327713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2369746 ≠ iter k 21327713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2057: u = 1 + 2057*4 = 8229, B = 4739986, arrivals 173/119. -/
theorem cell1_arrivals :
    iter 173 4739986 = 1 ∧ iter 119 42659873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4739986 ↔ P 42659873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 172, value 2. -/
theorem cell1_meet : iter 172 4739986 = iter 172 42659873 := by
  decide +kernel
/-- Cell 2 at j = 2057: u = 7 + 2057*8 = 16463, B = 9482770, arrivals 90/128. -/
theorem cell2_arrivals :
    iter 90 9482770 = 1 ∧ iter 128 85344929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9482770 ↔ P 85344929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 127, value 2. -/
theorem cell2_meet : iter 127 9482770 = iter 127 85344929 := by
  decide +kernel
/-- Cell 3 at j = 2057: u = 11 + 2057*16 = 32923, B = 18963730, arrivals 86/86. -/
theorem cell3_arrivals :
    iter 86 18963730 = 1 ∧ iter 86 170673569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18963730 ↔ P 170673569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 18246323. -/
theorem cell3_meet : iter 27 18963730 = iter 27 170673569 := by
  decide +kernel
/-- Cell 4 at j = 2057: u = 19 + 2057*32 = 65843, B = 37925650, arrivals 87/203. -/
theorem cell4_arrivals :
    iter 87 37925650 = 1 ∧ iter 203 341330849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37925650 ↔ P 341330849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 202, value 2. -/
theorem cell4_meet : iter 202 37925650 = iter 202 341330849 := by
  decide +kernel
/-- Cell 5 at j = 2057: u = 3 + 2057*64 = 131651, B = 75831058, arrivals 139/139. -/
theorem cell5_arrivals :
    iter 139 75831058 = 1 ∧ iter 139 682479521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75831058 ↔ P 682479521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 12810941. -/
theorem cell5_meet : iter 20 75831058 = iter 20 682479521 := by
  decide +kernel
/-- Cell 6 at j = 2057: u = 99 + 2057*128 = 263395, B = 151715602, arrivals 178/89. -/
theorem cell6_arrivals :
    iter 178 151715602 = 1 ∧ iter 89 1365440417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 151715602 ↔ P 1365440417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 151715602 ≠ iter k 1365440417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2057: u = 35 + 2057*256 = 526627, B = 303337234, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 303337234 = 1 ∧ iter 141 2730035105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 303337234 ↔ P 2730035105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 45551963. -/
theorem cell7_meet : iter 17 303337234 = iter 17 2730035105 := by
  decide +kernel
/-- Cell 8 at j = 2057: u = 419 + 2057*512 = 1053603, B = 606875410, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 606875410 = 1 ∧ iter 126 5461878689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606875410 ↔ P 5461878689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 34175288. -/
theorem cell8_meet : iter 20 606875410 = iter 20 5461878689 := by
  decide +kernel
/-- Cell 9 at j = 2057: u = 675 + 2057*1024 = 2107043, B = 1213656850, arrivals 108/108. -/
theorem cell9_arrivals :
    iter 108 1213656850 = 1 ∧ iter 108 10922911649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1213656850 ↔ P 10922911649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 34172642. -/
theorem cell9_meet : iter 21 1213656850 = iter 21 10922911649 := by
  decide +kernel
/-- Cell 10 at j = 2057: u = 163 + 2057*2048 = 4212899, B = 2426629906, arrivals 163/177. -/
theorem cell10_arrivals :
    iter 163 2426629906 = 1 ∧ iter 177 21839669153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2426629906 ↔ P 21839669153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2426629906 = iter 176 21839669153 := by
  decide +kernel
/-- Cell 11 at j = 2057: u = 1187 + 2057*4096 = 8426659, B = 4853755666, arrivals 129/164. -/
theorem cell11_arrivals :
    iter 129 4853755666 = 1 ∧ iter 164 43683800993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4853755666 ↔ P 43683800993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4853755666 ≠ iter k 43683800993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2057: u = 7331 + 2057*8192 = 16858275, B = 9710366482, arrivals 111/95. -/
theorem cell12_arrivals :
    iter 111 9710366482 = 1 ∧ iter 95 87393298337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9710366482 ↔ P 87393298337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 110, value 2. -/
theorem cell12_meet : iter 110 9710366482 = iter 110 87393298337 := by
  decide +kernel
/-- Cell 13 at j = 2057: u = 3235 + 2057*16384 = 33705123, B = 19414150930, arrivals 185/147. -/
theorem cell13_arrivals :
    iter 185 19414150930 = 1 ∧ iter 147 174727358369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19414150930 ↔ P 174727358369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 19414150930 = iter 184 174727358369 := by
  decide +kernel
/-- Cell 14 at j = 2057: u = 11427 + 2057*32768 = 67415203, B = 38831157010, arrivals 181/132. -/
theorem cell14_arrivals :
    iter 181 38831157010 = 1 ∧ iter 132 349480413089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38831157010 ↔ P 349480413089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38831157010 ≠ iter k 349480413089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2057: u = 27811 + 2057*131072 = 269642915, B = 155314319122, arrivals 188/115. -/
theorem cell16_arrivals :
    iter 188 155314319122 = 1 ∧ iter 115 1397828872097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155314319122 ↔ P 1397828872097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 155314319122 ≠ iter k 1397828872097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2057: u = 224419 + 2057*262144 = 539454627, B = 310725865234, arrivals 254/200. -/
theorem cell17_arrivals :
    iter 254 310725865234 = 1 ∧ iter 200 2796532787105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 310725865234 ↔ P 2796532787105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 253, value 2. -/
theorem cell17_meet : iter 253 310725865234 = iter 253 2796532787105 := by
  decide +kernel
/-- Cell 18 at j = 2057: u = 93347 + 2057*524288 = 1078553763, B = 621246967570, arrivals 136/136. -/
theorem cell18_arrivals :
    iter 136 621246967570 = 1 ∧ iter 136 5591222708129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 621246967570 ↔ P 5591222708129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 108, value 4124. -/
theorem cell18_meet : iter 108 621246967570 = iter 108 5591222708129 := by
  decide +kernel
/-- Cell 28 at j = 2057: u = 409824419 + 2057*452984832 = 932199623843, B = 536946983333650, arrivals 260/260. -/
theorem cell28_arrivals :
    iter 260 536946983333650 = 1 ∧ iter 260 4832522850002849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536946983333650 ↔ P 4832522850002849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 185, value 7742. -/
theorem cell28_meet : iter 185 536946983333650 = iter 185 4832522850002849 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2057: [0, 6, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2369746 ≠ iter k 21327713 ∧
    iter k 151715602 ≠ iter k 1365440417 ∧
    iter k 4853755666 ≠ iter k 43683800993 ∧
    iter k 38831157010 ≠ iter k 349480413089 ∧
    iter k 155314319122 ≠ iter k 1397828872097 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2057
